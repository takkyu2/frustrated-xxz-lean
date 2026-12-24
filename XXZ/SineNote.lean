module

public import XXZ.ChannelGain

/-!
# Skew-adjoint tones with prescribed spatial amplitudes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

open Spectral
variable {z : ℂ} {D E : Spot}

open Disk Ray
variable {H Z : BulkOp} {Ω : Set ℂ} {e : Bool} {f : Mask}
  {ι : Type} [Fintype ι] {T : ι → Tone} {P δ ε : ℝ}

variable {n : Note} {N : ι → Note} {G : BulkOp} {g : (L : ℕ) → Site L → ι}

def SineNote (n : Note) :=
  0 < n.v ∧ LocalSum n.op ∧ n.plus = false ∧ star n.op = -n.op

theorem SineNote.make (h : SineNote n) (hg : LocalSum G) (hs : star G = G) (he : 0 < ε) :
    ∃ p : Tone, p.Valid G ∧ p.v = n.v ∧ (p.X = 0 ∧ p.Y = n.op) ∧
      ∀ w, Passive G w → w (fine G p.R) ≤ ε ∧ |w p.boost - n.term G w| ≤ ε := by
  obtain ⟨hv,ha,hl,hn⟩ := h
  obtain ⟨M,R,hM,hR,hb⟩ := common_class hg ha
  have hp := pow_pos hv 2
  let η := min ε (ε*n.v^2)
  have hh : 0 < η := lt_min he (mul_pos he hp)
  have hk : η/n.v^2 ≤ ε := (div_le_iff₀ hp).mpr (min_le_right _ _)
  obtain ⟨p,hu⟩ := accurate hM hR hp hh
  refine ⟨sine G n.op n.v p,sin_valid hg hs ha hn hv _,rfl,⟨rfl,rfl⟩,?_⟩
  intro w hw
  have hd := hb w hw
  constructor
  · rw [sin_fine hw ha hn]
    exact (hu _ hd).1.trans (min_le_left _ _)
  rw [sin_boost hw ha hn,Note.term,symSign,hl,ite_eq_right (by decide : ¬ false = true),← sub_div,← neg_sub',abs_div,abs_neg]
  have ht := (hu.sandwich hp hd).1.trans hk
  norm_num
  linarith

theorem sine_retune (hg : LocalSum G) (hs : star G = G)
    (h : ∀ i, SineNote (N i)) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i, SineNote (retune N n i) ∧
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


theorem sine_chord (hg : LocalSum G) (hs : star G = G) (hl : Locked N P)
    (h : ∀ i, SineNote (N i)) (hm : ∀ i, (N i).op = spread (channel g i) A)
    (he : 0 < ε) (hd : 0 < δ) :
    ∃ T : ι → Tone, Chord G T P ∧ Masked A T ∧
      (∀ w, Arises G w → |w (effect T) - tune G N w| ≤ ε) ∧
      ∀ u : ℝ, ∀ w, Arises G w → w (fine G (leftOver T u)) < δ := by
  obtain ⟨η,hη,hh⟩ := distribute he ι
  let b := min η (δ/2/4^(Fintype.card ι))
  have hb : 0 < b := by unfold b; positivity
  choose T ht hv hy hk using fun i => (h i).make hg hs hb
  have hc : Chord G T P := by
    refine ⟨ht,fun i => ?_,fun i j hij => hl.2 ?_⟩
    · rw [hv]; exact hl.1 _
    exact (hv i).symm.trans (hij.trans (hv j))
  refine ⟨T,hc,sine_mask (fun i => (hy i).1) (fun i => (hy i).2.trans (hm i)),?_,?_⟩
  · intro w hw
    rw [effect,map_sum]
    exact hh _ (fun i => (N i).term G w) fun i =>
      (hk i w (hw.passive hg hs)).2.trans (min_le_left _ _)
  intro u w hw
  have hu := hw.passive hg hs
  apply (hc.guard hu hb.le (fun i => (hk i w hu).1) u).trans_lt
  have h₀ : b ≤ δ/2/4^(Fintype.card ι) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h₀
  linarith

end Iso

end XY.Square.Pulse
