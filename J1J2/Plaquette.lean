module

public import XXZ.ReflectTotal

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix

variable {X I : Type} [Fintype X] [Fintype I] {t K : ℝ}

/-- In the checkerboard gauge both coefficients change sign across the
particle-hole cut. Diagonals have the opposite hopping sign from axis bonds. -/
theorem cut_pair (d : Cut X I) (t K : ℝ) (ψ : Wave X) (i j : I) :
    bare t K ψ (d.l i) (d.r j) =
      -2*t*cross (d.pack ψ) (ladder i true) (ladder j true) -
        K*cross (d.pack ψ) (spinZ i) (spinZ j) := by
  have he := ((d.act_l i true).mul (d.act_r j false)).ev ψ
  have hg := ((d.act_zl i).mul (d.act_zr j)).ev ψ
  simp only [one_mul,mul_one,Bool.not_false] at he hg
  rw [bare,hop,he,hg]
  simp only [cross,conjTranspose_neg,Matrix.mul_neg,Matrix.neg_mul,trace_neg,Complex.neg_re]
  ring

theorem cross_sub (P A B : Op I) :
    cross P (A-B) (A-B) = cross P A A - cross P A B -
        cross P B A + cross P B B := by
  simp only [cross,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
  ring

theorem cross_add (P A B : Op I) :
    cross P (A+B) (A+B) = cross P A A + cross P A B +
        cross P B A + cross P B B := by
  simp only [cross,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,trace_add,Complex.add_re]
  ring

/-- Reflection-cut bridge combining two crossing axial bonds and both crossing diagonals of a plaquette,
whose hopping part tests a difference and whose longitudinal part tests a sum. -/
def bridge (d : Cut X I) (t K : ℝ) (ψ : Wave X) (i j : I) : ℝ :=
  bare t K ψ (d.l i) (d.r i) + bare t K ψ (d.l j) (d.r j) +
  bare (-t) K ψ (d.l i) (d.r j) + bare (-t) K ψ (d.l j) (d.r i)

theorem bridge_eq (d : Cut X I) (t K : ℝ) (ψ : Wave X) (i j : I) :
    bridge d t K ψ i j =
      -2*t*cross (d.pack ψ) (ladder i true - ladder j true)
        (ladder i true - ladder j true) -
      K*cross (d.pack ψ) (spinZ i + spinZ j) (spinZ i + spinZ j) := by
  simp only [bridge,cut_pair,cross_sub,cross_add]
  ring

theorem bridge_compare (d : Cut X I) (ht : 0 ≤ t) (hk : 0 ≤ K) (ψ : Wave X) (i j : I) :
    bridge d t K (d.first ψ) i j + bridge d t K (d.second ψ) i j ≤
      2 * bridge d t K ψ i j := by
  let A := ladder i true - ladder j true
  let B := spinZ i + spinZ j
  have he := mul_le_mul_of_nonneg_left (reflection (d.pack ψ) A A) ht
  have hf := mul_le_mul_of_nonneg_left (reflection (d.pack ψ) B B) hk
  simp only [bridge_eq,Cut.pack_first,Cut.pack_second]
  unfold A B at *
  linarith only [he,hf]

theorem face_left (d : Cut X I) (r : X → X) (hr : ∀ i, r (d.l i) = d.r i)
    (hl : Function.Involutive r) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (ψ : Wave X) (i j : I) :
    changePair d (bare t K) ψ r (d.l i) (r (d.l i)) +
    changePair d (bare t K) ψ r (d.l j) (r (d.l j)) +
    changePair d (bare (-t) K) ψ r (d.l i) (r (d.l j)) +
    changePair d (bare (-t) K) ψ r (d.l j) (r (d.l i)) ≤ 0 := by
  have h := bridge_compare d ht hk ψ i j
  have rev (k) : r (d.r k) = d.l k := by rw [← hr,hl]
  simp only [changePair,Mirror.loss,hr,rev,
    fun s φ i j => bare_comm s K φ (d.r i) (d.l j)]
  unfold bridge at h
  linarith only [h]


omit [Fintype X] in
theorem change_flip (d : Cut X I) (r : X → X) (hl : Function.Involutive r)
    (F : Wave X → X → X → ℝ) (ψ : Wave X) (x y : X) :
    changePair d F ψ r (r x) (r y) = changePair d F ψ r x y := by
  rw [changePair,hl,hl,add_comm]
  rfl

theorem face_compare (d : Cut X I) (r : X → X) (hr : ∀ i, r (d.l i) = d.r i)
    (hl : Function.Involutive r) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (ψ : Wave X) (i j : I) (x y : X)
    (hp : (x = d.l i ∧ y = d.l j) ∨ (x = d.r i ∧ y = d.r j)) :
    changePair d (bare t K) ψ r x (r x) +
    changePair d (bare t K) ψ r y (r y) +
    changePair d (bare (-t) K) ψ r x (r y) +
    changePair d (bare (-t) K) ψ r y (r x) ≤ 0 := by
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact face_left d r hr hl ht hk ψ i j
  rw [← hr,← hr]
  simp only [change_flip d r hl]
  exact face_left d r hr hl ht hk ψ i j

end FrustratedXXZ
