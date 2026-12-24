module

public import J1J2.Infrared

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

variable {ω : State} {t K g : ℝ} {z : ℂ}

theorem density_phase (hz : ‖z‖ = 1) (t K g : ℝ) (ω : State) :
    density t K g (phase z ω) = density t K g ω := by
  have he (x y) : phase z ω [(x,true),(y,false)] = ω [(x,true),(y,false)] :=
    phase_neutral hz _ _ (by simp [charge])
  have hi (x y) : phase z ω [(x,true),(x,false),(y,true),(y,false)] =
      ω [(x,true),(x,false),(y,true),(y,false)] := phase_neutral hz _ _ (by simp [charge])
  simp only [density,bondMean,pair,joint,he,hi]

theorem Minimizer.phase (h : Minimizer t K g ω) (hz : ‖z‖ = 1) :
    Minimizer t K g (XY.phase z ω) := by
  refine ⟨h.1.stationary.rotate (q := fun _ => z) (fun _ => hz) (by intros; rfl),?_⟩
  intro η he
  rw [density_phase hz]
  exact h.2 _ he

/-- Squared Bragg amplitude in the hopping gauge for the transverse X (false) or staggered longitudinal Z (true) channel. -/
def atom (q : Bool) (ω : State) := Gram.weight (kernel q ω)

def bx (ω : State) := atom false ω
def bySpin (ω : State) := atom false (XY.phase Complex.I ω)

theorem atom_z (h : TI ω) : atom true ω = bz ω := checker_weight h

theorem atom_nonneg (q : Bool) (h : TI ω) : 0 ≤ atom q ω :=
  Gram.weight_bound fun _ _ => (kernel_pos q h).nonneg _

def boxMoment (q : Bool) (L : ℕ) (ω : State) :=
  Gram.square (kernel q ω) (Square.square L)

theorem boxMoment_cont (q : Bool) (L : ℕ) : Continuous (boxMoment q L) := by
  unfold boxMoment Gram.square Gram.cross
  cases q <;> simp only [kernel,Bool.false_eq_true,ite_false,ite_true,transverseKernel,
    checker,checkerCorr,joint,corr] <;> fun_prop

theorem kernel_le (q : Bool) (h : TI ω) (x : Cell) : |kernel q ω x| ≤ 1 := by
  cases q
  · have hh (a b : Bool) := abs_le.mp ((Complex.abs_re_le_norm _).trans
      (h.1.bound [(0,a),(x,b)]))
    change |transverseKernel ω x| ≤ 1
    simp only [transverseKernel,Complex.add_re,abs_le]
    constructor <;> linarith only [hh true true,hh true false,hh false true,hh false false]
  · exact (checker_bound h 0 x).trans (by norm_num)

theorem moment_limit (q : Bool) (h : TI ω) :
    Tendsto (fun L => boxMoment q L ω) atTop (𝓝 (atom q ω)) := by
  have he := (kernel_pos q h).limit (kernel_le q h)
  simpa only [Gram.sample_window,boxMoment,atom,square_eq] using he

def irFactor (q : Bool) (t K g : ℝ) :=
  (1+g)*strength q t K / (4*Instrument.weight q ((1-2*g)*t) ((1-2*g)*K))

theorem weighted_pos {q : Bool} (hu : g < 1/2) (hp : 0 < Instrument.weight q t K) :
    0 < Instrument.weight q ((1-2*g)*t) ((1-2*g)*K) := by
  have hb : 0 < 1-2*g := by linarith
  cases q <;> simp [Instrument.weight] at hp ⊢
  · have : 0 < t := by linarith
    positivity
  · exact mul_pos hb hp

theorem atom_error (q : Bool) (ht : 0 ≤ t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : Minimizer t K g ω) (hp : 0 < Instrument.weight q t K) (L : ℕ) :
    boxMoment q L ω - atom q ω ≤ 3*Real.sqrt (irFactor q t K g) / (2*((L:ℝ)+3)) := by
  have hh := Instrument.Bound.square (infrared q ht hk hg hu.le hw (weighted_pos hu hp)) (kernel_pos q hw.1)
    (by omega) (site_inside L) (site_card L)
  push_cast at hh
  exact hh

theorem atom_far (q : Bool) (ht : 0 ≤ t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : Minimizer t K g ω) (hp : 0 < Instrument.weight q t K) :
    Tendsto (kernel q ω) cofinite (𝓝 (atom q ω)) :=
  Instrument.Bound.limit (infrared q ht hk hg hu.le hw (weighted_pos hu hp)) (kernel_pos q hw.1)

variable {ι : Type} {l : Filter ι} {v : ι → State} {u r s : ι → ℝ}

theorem error_goes (A : ℝ) :
    Tendsto (fun L : ℕ => A / (2*((L:ℝ)+3))) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono ?_
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  intro L
  linarith [Nat.cast_nonneg (α := ℝ) L]

theorem transfer {T : ℕ → State → ℝ} {W : State → ℝ} {A : ι → ℝ} {B : ℝ}
    (hv : Tendsto v l (𝓝 ω)) (hA : Tendsto A l (𝓝 B))
    (hc : ∀ L, Continuous (T L)) (hw : Tendsto (fun L => T L ω) atTop (𝓝 (W ω)))
    (hl : ∀ᶠ i in l, ∀ L, W (v i) ≤ T L (v i))
    (hu : ∀ᶠ i in l, ∀ L, T L (v i) - W (v i) ≤ A i / (2*((L:ℝ)+3))) :
    Tendsto (fun i => W (v i)) l (𝓝 (W ω)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · obtain ⟨L,hL⟩ := ((hw.sub (error_goes B)).eventually (lt_mem_nhds
      (show a < W ω - 0 by simpa using ha))).exists
    have he := ((hc L).continuousAt.tendsto.comp hv).sub (hA.div_const (2*((L:ℝ)+3)))
    filter_upwards [he.eventually (lt_mem_nhds hL),hu] with i hi hu'
    exact hi.trans_le (sub_le_comm.mp (hu' L))
  · obtain ⟨L,hL⟩ := (hw.eventually (gt_mem_nhds hb)).exists
    filter_upwards [((hc L).continuousAt.tendsto.comp hv).eventually (gt_mem_nhds hL),hl] with i hi hi'
    exact (hi' L).trans_lt hi

theorem atom_continuity (q : Bool) (hv : Tendsto v l (𝓝 ω)) (hω : TI ω)
    (ht : Tendsto u l (𝓝 t)) (hk : Tendsto r l (𝓝 K)) (hg : Tendsto s l (𝓝 g))
    (hu : g < 1/2) (hp : 0 < Instrument.weight q t K)
    (h : ∀ᶠ i in l, 0 ≤ u i ∧ 0 ≤ r i ∧ 0 ≤ s i ∧ Minimizer (u i) (r i) (s i) (v i)) :
    Tendsto (fun i => atom q (v i)) l (𝓝 (atom q ω)) := by
  have hw : Tendsto (fun i => Instrument.weight q (u i) (r i)) l (𝓝 (Instrument.weight q t K)) := by
    cases q
    · exact ht.const_mul 2
    · exact hk
  have hc : Tendsto (fun i => irFactor q (u i) (r i) (s i)) l (𝓝 (irFactor q t K g)) := by
    have hn := (mul_pos (by norm_num : (0:ℝ)<4) (weighted_pos hu hp)).ne'
    unfold irFactor
    apply Tendsto.div _ _ hn
    · apply (hg.const_add 1).mul
      cases q
      · exact ((ht.const_mul 2).add hk).const_mul 2
      · exact ht.const_mul 16
    · have hl := (hg.const_mul 2).const_sub 1
      apply Tendsto.const_mul
      cases q
      · exact (hl.mul ht).const_mul 2
      · exact hl.mul hk
  refine transfer (T := boxMoment q) hv (hc.sqrt.const_mul 3) (boxMoment_cont q)
    (moment_limit q hω) ?_ ?_
  · filter_upwards [h] with i hi
    exact fun _ => (kernel_pos q hi.2.2.2.1).weight_le _ Finset.univ_nonempty.map
  · filter_upwards [h,hg.eventually (gt_mem_nhds hu),hw.eventually (lt_mem_nhds hp)] with i hi he ha
    exact atom_error q hi.1 hi.2.1 hi.2.2.1 he hi.2.2.2 ha

end FrustratedXXZ
