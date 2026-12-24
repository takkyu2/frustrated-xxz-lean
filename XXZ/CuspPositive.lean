module

public import XXZ.TimeOrbit
public import XXZ.WallStep
public import XXZ.FacetMajor

/-!
# Positive word insertions and a nonnegative generator up to a scalar
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset Matrix NormedSpace Selection Pulse.Iso
open scoped ComplexOrder Matrix.Norms.Operator

variable {t K μ h β E : ℝ} {L : ℕ} {η : State}
  {q : Box t K μ} {s : Series t K μ η} {X : Type} [Fintype X]
  {A B : Op X} {i j k : Cell} {d b : Bool}

abbrev Bright (A : Op X) := Walls.Good A

theorem compose (ha : Bright A) (hb : Bright B) : Bright (A*B) := by
  intro σ τ
  rw [Matrix.mul_apply]
  exact sum_nonneg fun γ _ => mul_nonneg (ha σ γ) (hb γ τ)

omit [Fintype X] in
theorem ladder_nn (x : X) (b : Bool) : Bright (ladder x b) := by
  intro σ τ
  rw [ladder,of_apply]
  split <;> simp

theorem words (w : Word X) : Bright (wordOp w) := by
  induction w with
  | nil => intro σ τ; simp [wordOp,Matrix.one_apply]; split <;> simp
  | cons z w ih =>
    rw [wordOp_cons]
    exact compose (ladder_nn _ _) ih

theorem source : Bright (XY.transverse X) := by
  intro σ τ
  rw [XY.transverse,Matrix.sum_apply]
  refine sum_nonneg fun x _ => ?_
  rw [Matrix.add_apply,ladder_adj]
  exact add_nonneg (ladder_nn ..) (ladder_nn ..)

theorem value (q : Box t K μ) {A : Op (Site q.L)} (ha : Bright A) :
    0 ≤ ev q.v A := by
  have hn (σ) : 0 ≤ q.v σ := by
    refine Complex.nonneg_iff.mpr ⟨q.nn σ,?_⟩
    have he := congrArg Complex.im (q.real σ)
    rw [Complex.conj_im] at he
    linarith
  unfold ev
  refine sum_nonneg fun σ _ => ?_
  rw [q.real σ,mulVec_apply,dotProduct]
  exact mul_nonneg (hn _) (sum_nonneg fun τ _ => mul_nonneg (ha σ τ) (hn τ))

theorem center (ht : 0 < t) (hk : 2*t ≤ K) (hh : 0 ≤ h) :
    Bright (-fieldOp t K (2*K) h L) := by
  rw [fieldOp,sub_eq_add_neg,neg_add,neg_neg,← Crown.evolution_eq]
  intro σ τ
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Crown.evolution,Matrix.sum_apply]
  refine add_nonneg (sum_nonneg fun m _ => ?_) (mul_nonneg (Facet.ofReal_nn hh) (source σ τ))
  rw [Matrix.smul_apply,smul_eq_mul]
  refine mul_nonneg (Facet.ofReal_nn (by unfold Crown.rate; split <;> linarith)) ?_
  rw [show Crown.stamp m = Crown.localOp (some m) from rfl,Crown.local_eq]
  split <;> simp

end XY.Square.Cusp
