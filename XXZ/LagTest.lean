module

public import XXZ.SplitLimit

/-!
# From imaginary-time factorization to annihilation of stationary test vectors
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

variable {X : Type} [Fintype X] {q : Box t K μ} {s : Series t K μ η}
  {h δ : ℝ} {L : ℕ} {φ : Wave (Site L)}

open Real

theorem lag_centered (hs : ∀ i, PureField (s.p i)) (hr : Zone t K)
    (hw : AlignedState t K μ η) (ha : RealSpot A) (hz : measureAt t K μ η A = 0) :
    Tendsto (lagMass s A) tailF (𝓝 0) := by
  let y (p : ℕ × ℕ) := (ev (s.p p.2).v (A (s.p p.2).L 0)).re
  have hy : Tendsto y tailF (𝓝 0) := by
    rw [← hz]
    exact ((s.evaluate hw.minimum ha.patch (fun _ => 0)).comp iter_i).mono_left tail_le
  have hh := Complex.continuous_re.continuousAt.tendsto.comp
    (cov_limit hs hr hw ha.patch.adj ha.patch)
  have hu := (hy.mul hy).sub hh
  rw [mul_zero,Complex.zero_re,sub_zero] at hu
  apply hu.congr
  intro p
  change y p * y p - (Upper.cov (s.p p.2).v (through (s.p p.2) p.1)
    (A (s.p p.2).L 0)ᴴ (A (s.p p.2).L 0)).re = _
  rw [Upper.cov,through_read,br_self,ev_adjoint,Complex.sub_re,Complex.ofReal_re,
    Complex.mul_re,Complex.conj_re,(ha.fix _ _).real (s.p p.2).real,mul_zero,sub_zero]
  unfold lagMass y
  ring

theorem lag_estimate (hp : PureField q) (hr : Zone t K) (n : ℕ) (A B : Spot)
    (hb : mass (Selection.act q B 0) ≤ C) :
    |(br (Selection.act q A 0) (Selection.act q B 0)).re| ≤
      √(mass (delayed q n A)) * √C +
        √(mass (Selection.act q A 0)) * √(duration n * (ev (Selection.act q B 0) q.H).re) := by
  let u := Selection.act q A 0
  let v := Selection.act q B 0
  let T := Upper.kernel q.H (duration n)
  have he : br u v = br (T *ᵥ u) v + br u (v-T *ᵥ v) := by
    rw [XY.br_sub,br_adj,show Tᴴ = T from (hp.flow hr (duration_pos n).le).symm.eq]
    abel
  rw [he,Complex.add_re]
  refine (abs_add_le _ _).trans (add_le_add ((br_abs _ _).trans ?_) ((br_abs _ _).trans ?_))
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hp.before (duration_pos n).le v))
    (Real.sqrt_nonneg _)

theorem accelerate {F : ℕ → Spot} (hw : Minimizes t K μ η) (hf : Cheap t K μ η F) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun n => duration n * fare t K μ η (F (k n))) atTop (𝓝 0) := by
  have hh (n) : ∃ i, n ≤ i ∧ fare t K μ η (F i) < (1/duration n)^2 := by
    have hd := duration_pos n
    exact ((eventually_ge_atTop n).and (hf.vanishes.eventually
      (gt_mem_nhds (show 0 < (1/duration n)^2 by positivity)))).exists
  choose k hk he using hh
  refine ⟨k,tendsto_atTop_mono hk tendsto_id,?_⟩
  apply squeeze_zero (fun n => mul_nonneg (duration_pos n).le (fare_nn hw (hf.patch _))) _
    (show Tendsto (fun n => 1/duration n) atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
  intro n
  have hd := duration_pos n
  exact (mul_le_mul_of_nonneg_left (he n).le hd.le).trans_eq (by field_simp)

theorem silent_lag (hs : ∀ i, PureField (s.p i)) (hr : Zone t K)
    (hw : Minimizes t K μ η) (ha : PatchOp A) (hz : Tendsto (lagMass s A) tailF (𝓝 0)) :
    Silent t K μ η A := by
  apply silent_criterion hw ha
  intro F hf y hy
  obtain ⟨C,hc,hb⟩ := hf.bound
  obtain ⟨k,hk,hf'⟩ := accelerate hw hf
  let u (p : ℕ × ℕ) := Selection.act (s.p p.2) A 0
  let v (p : ℕ × ℕ) := Selection.act (s.p p.2) (F (k p.1)) 0
  have hv : ∀ᶠ p in iter, mass (v p) ≤ C+1 := by
    apply iter_in.mpr
    refine Eventually.of_forall fun n => ?_
    exact ((s.mass hw (hf.patch (k n)) (fun _ => 0)).eventually
      (gt_mem_nhds ((hb _).trans_lt (lt_add_one C)))).mono fun _ h => le_of_lt h
  have he : Tendsto (fun p => (br (u p) (v p)).re) iter (𝓝 y) :=
    tendsto_iter (fun n => s.overlap hw ha (hf.patch (k n)) (fun _ => 0)) (hy.comp hk)
  have hl : Tendsto (fun p => duration p.1 * (ev (v p) (s.p p.2).H).re) iter (𝓝 0) :=
    tendsto_iter (fun n => (s.charge hw (hf.patch (k n)) (fun _ => 0)).const_mul _) hf'
  have hu : Tendsto (fun p => mass (u p)) iter (𝓝 (size t K μ η A)) :=
    (s.mass hw ha (fun _ => 0)).comp iter_i
  have hx := (hz.sqrt.mul_const (√(C+1))).add ((hu.sqrt.mul hl.sqrt).mono_left tail_le)
  have ht := le_of_tendsto_of_tendsto (he.abs.mono_left tail_le) hx
    ((hv.filter_mono tail_le).mono fun p hp => lag_estimate (hs p.2) hr p.1 A (F (k p.1)) hp)
  simpa using ht

theorem centered_silent (hr : Region t K μ) (hη : Minimizes t K μ η)
    (hm : transverse η = M t K μ) (ha : RealSpot A) (hz : measureAt t K μ η A = 0) :
    Silent t K μ η A := by
  obtain ⟨s,hs⟩ := pure_series hr hη hm
  exact silent_lag hs hr.zone hη ha.patch (lag_centered hs hr.zone (top_aligned hr hη hm) ha hz)


end Iso

end XY.Square.Pulse
