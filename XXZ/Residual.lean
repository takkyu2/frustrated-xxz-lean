module

public import XXZ.Optical

/-!
# A variational formula in odd spectral moments at strictly positive frequency
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


abbrev Coeff := ℕ →₀ ℝ

def poly (p : Coeff) (x : ℝ) := p.sum fun k a => a*x^(2*k)
def rem (ν : ℝ) (p : Coeff) (x : ℝ) := 1 - (x^2+ν^2)*poly p x
def loss (s : Lines) (ν : ℝ) (p : Coeff) :=
  ∑ i, s.weight i * Lines.kernel ν (s.gap i) * rem ν p (s.gap i)^2

def reward (s : Lines) (ν : ℝ) (p : Coeff) :=
  ∑ i, s.weight i * s.gap i *
    (2*poly p (s.gap i) - ((s.gap i)^2+ν^2)*poly p (s.gap i)^2)

def drift (s : Lines) (ν : ℝ) (p q : Coeff) :=
  ∑ i, s.weight i * s.gap i * rem ν p (s.gap i) * poly q (s.gap i)

def slope (s : Lines) (ν : ℝ) (q : Coeff) :=
  ∑ i, s.weight i * s.gap i * ((s.gap i)^2+ν^2)*poly q (s.gap i)^2

variable {s : Lines} {ν : ℝ} {p q : Coeff}

theorem poly_move (p q : Coeff) (t x : ℝ) : poly (p + t • q) x = poly p x + t*poly q x := by
  rw [poly,Finsupp.sum_add_index' (by simp) (by intros; ring),Finsupp.sum_smul_index (by simp)]
  simp [poly,Finsupp.sum,Finset.mul_sum,mul_assoc]

theorem poly_unit (n : ℕ) (x : ℝ) : poly (Finsupp.single n 1) x = x^(2*n) := by
  rw [poly,Finsupp.sum_single_index (by simp),one_mul]

theorem loss_nonneg (s : Lines) (ν : ℝ) (p : Coeff) : 0 ≤ loss s ν p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (s.weight_nn _)
    (Lines.kernel_nn _ (s.gap_nn i))) (sq_nonneg _)

theorem loss_zero (s : Lines) (ν : ℝ) : loss s ν 0 = s.response ν := by
  simp [loss,rem,poly,Lines.response]

theorem loss_eq (hν : 0 < ν) (s : Lines) (p : Coeff) :
    loss s ν p = s.response ν - reward s ν p := by
  rw [loss,Lines.response,reward,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold Lines.kernel rem
  have hp : 0 < s.gap i ^ 2 + ν^2 := by positivity
  field_simp
  ring

theorem loss_move (hν : 0 < ν) (s : Lines) (p q : Coeff) (t : ℝ) :
    loss s ν (p + t • q) = loss s ν p - 2*t*drift s ν p q + t^2*slope s ν q := by
  simp only [loss_eq hν,reward,slope,drift,rem,poly_move,Finset.mul_sum]
  have he (a b c d : ℝ) : a-b-c+d = a-(b+c-d) := by ring
  rw [he,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem loss_drift (hν : 0 < ν) (s : Lines) (p : Coeff) :
    loss s ν p = (∑ i, s.weight i * rem ν p (s.gap i) * Lines.kernel ν (s.gap i)) -
      drift s ν p p := by
  rw [loss,drift,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Lines.kernel rem
  have hp : 0 < s.gap i ^ 2 + ν^2 := by positivity
  field_simp

theorem slope_bound (hν : 0 < ν) (s : Lines) (p : Coeff) :
    slope s ν p ≤ 2*loss s ν p + 2*s.response ν := by
  rw [slope,loss,Lines.response,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let x := s.gap i
  have hx : 0 ≤ x := s.gap_nn i
  have hw := s.weight_nn i
  have hp : 0 < s.gap i ^ 2 + ν^2 := by positivity
  unfold Lines.kernel rem
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg hw hx)
    (sq_nonneg (2-((s.gap i)^2+ν^2)*poly p (s.gap i)))]

end XY.Square.Dynamic
