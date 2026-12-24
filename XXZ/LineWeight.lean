module

public import XXZ.Residual

/-!
# Factorial moments after signed reweighting by a least-squares residual
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


open Jet
variable {s : Lines} {M R ν C : ℝ}

def side (b : Bool) (r : ℝ) := if b then max r 0 else max (-r) 0

def part (s : Lines) (ν : ℝ) (p : Coeff) (b : Bool) : Lines where
  box := s.box
  gap := s.gap
  weight i := s.weight i * side b (rem ν p (s.gap i))
  gap_nn := s.gap_nn
  weight_nn i := mul_nonneg (s.weight_nn i) (by cases b <;> exact le_max_right _ _)

theorem split_side (r : ℝ) : side true r - side false r = r := by
  simp only [side,ite_true,Bool.false_eq_true,ite_false]
  grind

theorem part_response (s : Lines) (p : Coeff) (ν : ℝ) :
    (part s ν p true).response ν - (part s ν p false).response ν =
      ∑ i, s.weight i * rem ν p (s.gap i) * Lines.kernel ν (s.gap i) := by
  change (∑ i, s.weight i * side true (rem ν p (s.gap i)) * Lines.kernel ν (s.gap i)) -
    (∑ i, s.weight i * side false (rem ν p (s.gap i)) * Lines.kernel ν (s.gap i)) = _
  simp only [← Finset.sum_sub_distrib,← sub_mul,← mul_sub,split_side]

theorem part_moment (s : Lines) (p : Coeff) (ν : ℝ) (m : ℕ) :
    (part s ν p true).moment (2*m+1) - (part s ν p false).moment (2*m+1) =
      drift s ν p (Finsupp.single m 1) := by
  change (∑ i, s.weight i * side true (rem ν p (s.gap i)) * s.gap i^(2*m+1)) -
    (∑ i, s.weight i * side false (rem ν p (s.gap i)) * s.gap i^(2*m+1)) = _
  simp only [← Finset.sum_sub_distrib,← sub_mul,← mul_sub,split_side,
    drift,poly_unit,pow_succ]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem scaled_point (hν : 0 < ν) (x w r A : ℝ) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hA : 0 ≤ A) (b : Bool) (m : ℕ) :
    2*A*(w*side b r*x^(m+1)) ≤ A^2*(w*Lines.kernel ν x*r^2) +
      w*x^((m+1+(m+1))+1) + ν^2*(w*x^(m+m+1)) := by
  have ha : side b r ≤ |r| := by
    cases b
    · exact max_le (neg_le_abs _) (abs_nonneg _)
    · exact max_le (le_abs_self _) (abs_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hw) (by positivity))
    (by positivity : 0 ≤ 2*A))
  have hp : 0 < x^2 + ν^2 := by positivity
  have hh := mul_nonneg (mul_nonneg hw hx) (sq_nonneg (A*|r| - (x^2+ν^2)*x^m))
  unfold Lines.kernel
  simp only [pow_add,pow_one]
  field_simp
  simp only [sub_sq,mul_pow,sq_abs] at hh
  linarith only [hh]

theorem growth₂ (hr : 1 ≤ R) (n : ℕ) :
    grow R (n+n+1) ≤ (grow (4*R) n)^2 * (2*R) := by
  have h0 : 0 < R := by linarith
  refine (grow_add h0.le _ _).trans ?_
  rw [show grow (2*R) 1 = 2*R by simp [grow]]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sq,show 4*R = 2*(2*R) by ring]
  exact grow_add (by positivity) n n

theorem growth_up (hr : 1 ≤ R) (n : ℕ) :
    grow (4*R) n ≤ grow (4*R) (n+1) := by
  unfold grow
  have h0 : 0 < R := by linarith
  exact mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega))
    (by exact_mod_cast Nat.factorial_le (show n ≤ n+1 by omega)) (by positivity) (by positivity)

theorem part_control (hν : 0 < ν) (hr : 1 ≤ R) (hm : 0 ≤ M) (hs : s.Controlled M R)
    (p : Coeff) (b : Bool) (hl : loss s ν p ≤ C) :
    (part s ν p b).Controlled ((C + (1+ν^2)*M*(2*R))/2) (4*R) := by
  rintro n hn
  cases n with
  | zero => simp at hn
  | succ m =>
    let A := grow (4*R) (m+1)
    have h0 : 0 < R := by linarith
    have hp : 0 < A := by unfold A grow; positivity
    have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      scaled_point hν _ _ (rem ν p (s.gap i)) A (s.gap_nn i) (s.weight_nn i) hp.le b m
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at he
    change 2*A*(part s ν p b).moment (m+1) ≤ A^2*loss s ν p +
      s.moment (m+1+(m+1)+1) + ν^2*s.moment (m+m+1) at he
    have hu (k : ℕ) (hk : grow (4*R) k ≤ A) :
        s.moment (k+k+1) ≤ M * (A^2*(2*R)) :=
      (hs _ (show Odd (k+k+1) from ⟨k,by omega⟩)).trans (mul_le_mul_of_nonneg_left
        ((growth₂ hr k).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by unfold grow; positivity) hk 2) (by positivity))) hm)
    apply le_of_mul_le_mul_left _ (show 0 < 2*A by positivity)
    change _ ≤ 2*A*(_*A)
    linarith only [he,mul_le_mul_of_nonneg_left hl (sq_nonneg A),hu (m+1) le_rfl,
      mul_le_mul_of_nonneg_left (hu m (growth_up hr m)) (sq_nonneg ν)]

end XY.Square.Dynamic
