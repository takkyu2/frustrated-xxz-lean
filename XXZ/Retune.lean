module

public import XXZ.Composed
public import XXZ.Frequency

/-!
# Separating repeated frequencies on a common harmonic grid
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] {G : BulkOp} {N : ι → Note}
  {P M ε δ : ℝ} {B : Signal} {J : ℝ → BulkOp} {f : ℝ → ℝ}

def coarse (N : ι → Note) (n : ℕ) (i : ι) :=
  (Fintype.card ι + 1) * ⌈(n:ℝ)*(N i).v⌉₊ + (Fintype.equivFin ι i).val

def retune (N : ι → Note) (n : ℕ) (i : ι) : Note :=
  { N i with v := coarse N n i / ((n:ℝ)*(Fintype.card ι+1 : ℝ)) }

theorem retune_lock (N : ι → Note) {n : ℕ} (hn : 0 < n) :
    ∃ P : ℝ, 0 < P ∧ Locked (retune N n) P := by
  let k := Fintype.card ι + 1
  have hp : 0 < (n:ℝ)*(Fintype.card ι+1 : ℝ) := by positivity
  refine ⟨(n:ℝ)*(Fintype.card ι+1 : ℝ)*(2*Real.pi), by positivity,?_,?_⟩
  · intro i
    unfold EvenTone retune
    dsimp only
    rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']
    have hc := Real.cos_nat_mul_two_pi (coarse N n i)
    refine ⟨hc,?_⟩
    have hh := Real.sin_sq_add_cos_sq ((coarse N n i:ℝ)*(2*Real.pi))
    rw [hc] at hh
    nlinarith
  intro i j h
  simp only [retune,div_left_inj₀ hp.ne',Nat.cast_inj] at h
  have hh (i : ι) : coarse N n i % k = (Fintype.equivFin ι i).val := by
    rw [coarse,show Fintype.card ι + 1 = k from rfl,Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (Fintype.equivFin ι i).isLt)]
  apply (Fintype.equivFin ι).injective
  exact Fin.ext (by rw [← hh,← hh,h])

theorem retune_dist (N : ι → Note) {n : ℕ} (hn : 0 < n) (i : ι) (hv : 0 < (N i).v) :
    (N i).v ≤ (retune N n i).v ∧ (retune N n i).v ≤ (N i).v + 2/n := by
  have hz : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk : 0 < (Fintype.card ι:ℝ)+1 := by positivity
  have hi : ((Fintype.equivFin ι i).val:ℝ) < Fintype.card ι := by
    exact_mod_cast (Fintype.equivFin ι i).isLt
  dsimp only [retune,coarse]
  push_cast
  constructor
  · rw [le_div_iff₀ (mul_pos hz hk)]
    linarith only [mul_le_mul_of_nonneg_left (Nat.le_ceil ((n:ℝ)*(N i).v)) hk.le,
      Nat.cast_nonneg (α := ℝ) (Fintype.equivFin ι i).val]
  rw [div_le_iff₀ (mul_pos hz hk),add_mul (N i).v,← mul_assoc (2 / _),div_mul_cancel₀ _ hz.ne']
  linarith only [mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (mul_pos hz hv).le) hk,hi]

theorem retune_close (hg : LocalSum G) (hs : star G = G)
    (h : ∀ i, (N i).Works) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i, (retune N n i).Works ∧
      ∀ w, Arises G w → |(retune N n i).term G w - (N i).term G w| ≤ ε := by
  rw [eventually_all]
  intro i
  obtain ⟨hv,ha,hb,hh⟩ := h i
  obtain ⟨M,R,_,_,hk⟩ := common_class hg ha
  have ho : Tendsto (fun n => (retune N n i).v) atTop (𝓝 (N i).v) := by
    have hc : Tendsto (fun n : ℕ => (N i).v + 2/n) atTop (𝓝 (N i).v) := by
      simpa using (tendsto_const_nhds (x := (N i).v)).add
        ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.squeeze' hc
      ((eventually_gt_atTop 0).mono fun n hn => (retune_dist N hn i hv).1)
      ((eventually_gt_atTop 0).mono fun n hn => (retune_dist N hn i hv).2)
  have hu : Tendsto (fun n => ((retune N n i).v^2-(N i).v^2)*(M/(N i).v^2)/(N i).v^2)
      atTop (𝓝 0) := by
    rw [show (0:ℝ) = ((N i).v^2-(N i).v^2)*(M/(N i).v^2)/(N i).v^2 by ring]
    exact (((ho.pow 2).sub_const ((N i).v^2)).mul_const (M/(N i).v^2)).div_const ((N i).v^2)
  filter_upwards [hu.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with n hn hn'
  have hl := (retune_dist N hn' i hv).1
  refine ⟨⟨hv.trans_le hl,ha,hb,hh⟩,fun w hw => ?_⟩
  unfold Note.term
  rw [show (retune N n i).plus = (N i).plus from rfl, sign_sub]
  have h₁ := (hk w (hw.passive hg hs)).frequency (pow_pos hv 2) (pow_le_pow_left₀ hv.le hl 2)
  change |Spectral.response (lines G w (N i).op) ((retune N n i).v^2) - _|/2 ≤ ε
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans (h₁.trans hn.le)

theorem test (hc : Carrier G B J) (hf : Continuous f)
    (h : ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ (ι : Type) (_ : Fintype ι) (N : ι → Note), Fits G J f M ε N) :
    Ray.Envelope f := by
  apply locked_test hc hf
  intro M ε hM he
  obtain ⟨ι,hi,N,hh⟩ := h M (ε/2) hM (by positivity)
  obtain ⟨η,hη,ht⟩ := distribute (half_pos he) ι
  obtain ⟨n,hn,hr⟩ := ((eventually_gt_atTop 0).and
    (retune_close hc.localG hc.self hh.ok hη)).exists
  obtain ⟨P,hp,hl⟩ := retune_lock N hn
  have H (w : Observer) (hw : Arises G w) :
      |tune G (retune N n) w - tune G N w| ≤ ε/2 :=
    ht _ _ (fun i => (hr i).2 w hw)
  refine ⟨ι,hi,_,P,hp,hl,fun i => (hr i).1,?_,?_⟩
  · intro x hx w hw
    linarith only [hh.upper x hx w hw,(abs_le.mp (H w hw)).2]
  intro x hx
  obtain ⟨w,hw,hx'⟩ := hh.lower x hx
  exact ⟨w,hw,by linarith only [hx',(abs_le.mp (H w hw.arises)).1]⟩

end XY.Square.Pulse
