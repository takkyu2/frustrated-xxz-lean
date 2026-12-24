module

public import XXZ.TimeModel
public import XXZ.Sphere

/-!
# Bounded evolution equations and a uniform local uniqueness estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Time

open Expansion Finset Set Matrix
open scoped Matrix.Norms.L2Operator

abbrev TableFlow := Word Cell → ℝ → State

variable {t K μ h E r s y z R D : ℝ} {ω η : State} {u v w : Word Cell}
  {c d : Weights} {F G : ℝ → State} {P Q : TableFlow}

theorem identical (t K μ : ℝ) (ω : State) :
    timeLayer (timeField t K μ 0) ω = Expansion.layer (field t K μ 0) ω := by
  funext w
  induction w generalizing ω with
  | nil => rfl
  | cons a w ih =>
    change timeSingle (timeField t K μ 0) (fun v => ω (v++w)) a +
      timeLayer (timeField t K μ 0) (fun v => ω (a::v)) w = _
    rw [Expansion.layer,ih]
    rfl

structure Solution (c : Weights) (F : ℝ → State) : Prop where
  small : ∀ v s, 0 ≤ s → ‖F s v‖ ≤ 1
  deriv : ∀ v s, 0 ≤ s → HasDerivWithinAt (fun r => F r v)
    (-Expansion.layer c (F s) v) (Ici 0) s

theorem eqn (h : Euclidean t K μ ω P) (u : Word Cell) :
    Solution (field t K μ 0) (P u) where
  small v s hs := (h.2 u v s hs).1
  deriv v s hs := by rw [← identical]; exact (h.2 u v s hs).2

theorem layer_sub (c : Weights) (ω η : State) (u : Word Cell) :
    Expansion.layer c (ω - η) u = Expansion.layer c ω u - Expansion.layer c η u := by
  induction u generalizing ω η with
  | nil => simp [Expansion.layer]
  | cons x u ih =>
    have he : (fun w => (ω-η) (x::w)) = (fun w => ω (x::w)) - (fun w => η (x::w)) := rfl
    rw [Expansion.layer,Expansion.layer,Expansion.layer,he,ih]
    simp only [Expansion.single,Pi.sub_apply]
    rw [add_sub_add_comm]
    congr 1
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by
      rw [← mul_sub,← sum_sub_distrib]
      exact congrArg _ (sum_congr rfl fun _ _ => by ring)

def error (D z : ℝ) (m n : ℕ) :=
  2 * ((m+n).choose n : ℝ) * (32*D)^n * z^n

theorem derivative (D s : ℝ) (m n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => error D (y-s) m (n+1))
      (4*(m+1)*(8*D)*error D (x-s) (m+1) n) x := by
  have hh := Nat.choose_succ_right_eq (m+(n+1)) n
  rw [show m+(n+1)-n=m+1 by omega,show m+(n+1)=m+1+n by omega] at hh
  have hc : ((m+(n+1)).choose (n+1) : ℝ)*(n+1) = ((m+1+n).choose n:ℝ)*(m+1) := by
    rw [show m+(n+1)=m+1+n by omega]
    exact_mod_cast hh
  unfold error
  convert (((hasDerivAt_id' x).sub_const s).pow (n+1)).const_mul
    (2 * ((m+(n+1)).choose (n+1):ℝ) * (32*D)^(n+1)) using 1
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  rw [pow_succ]
  linear_combination -2 * (32*D)^n * (32*D) * (x-s)^n * hc

end Time

end XY.Square
