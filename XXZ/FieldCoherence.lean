module

public import XXZ.FieldOrbit

/-!
# Pointwise coherence and zero stationary gradients at nonzero isotropic field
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

variable {e : Bool} {f : Curve}

theorem zero_grad (ht : 0 < t) (hk : |K| ≤ 2*t) (ha : Agree t K μ)
    (hw : Minimizes t K μ ω) (i : Cell) (a d : Bool) :
    residue t K μ (diff d i (i+step a)) ω = 0 := by
  obtain ⟨η,hη,hm⟩ := aligned_max ht K μ
  let j := i+step a
  have he := diff_residue hw hη.minimum (ha _ _ hw hη.minimum) i j
  have hh : residue t K μ (diff false i j) η = 0 :=
    ((hη.skew ht i).sub (hη.skew ht j)).residue_eq hη.minimum (diff_drive false i j)
  have hl : residue t K μ (diff true i j) η ≤ 0 := by
    simpa only [hm,sub_self,mul_zero] using closed_control ht hk μ η hη i a
  have hu (d) := (residue_bounds hw (diff_drive d i j).patch).1
  change residue t K μ (diff d i j) ω = 0
  cases d <;> linarith only [he,hh,hl,hu true,hu false]

theorem flat_of_agree (ht : 0 < t) (hk : |K| ≤ 2*t) (ha : Agree t K μ) :
    NoGrad t K μ := by
  intro ω hw d x y
  let f (i : Cell) := Silent t K μ ω (exciter d i - exciter d 0)
  have he (a i) : f (i+step a) = f i := by
    apply propext
    have hh : Silent t K μ ω (exciter d i - exciter d (i+step a)) :=
      (silent_iff hw (diff_drive d i (i+step a))).mpr (zero_grad ht hk ha hw i a d)
    exact ⟨fun hi => by
      unfold f at *
      simpa only [sub_add_sub_cancel] using hh.add hi,
      fun hi => by
        unfold f at *
        simpa only [sub_sub_sub_cancel_left] using hi.sub hh⟩
  have hu (i : Cell) : f i := by
    rw [constant_of_steps f he i]
    simp [f,Silent.zero]
  have hh := (hu x).sub (hu y)
  simpa only [sub_sub_sub_cancel_right] using hh


theorem field_limit (ht : 0 < t) (hn : μ ≠ 4*t) (hw : Minimizes t (2*t) μ ω) :
    Tendsto (corr ω 0) cofinite (𝓝 (((M t (2*t) μ)^2/4 : ℝ) : ℂ)) := by
  have ha := field_agree ht hn
  rw [← ha.M_sq hw]
  exact (flat_of_agree ht (abs_of_pos (by positivity)).le ha).pair_limit ht hw

end Iso

end XY.Square.Pulse
