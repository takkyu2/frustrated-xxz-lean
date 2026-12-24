module

public import J1J2.SlantTile
public import J1J2.SlantGraph

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Slant

open XY XY.Square XY.Square.Instrument XY.Square.Switch Neel Finset Matrix

variable {ω η : State} {k : Cell → ℝ} {I O : Type} [Fintype I] [Fintype O]

def twin (u : I → ℝ) (z : I × Bool) := u z.1

theorem twin_norm (u : I → ℝ) :
    (∑ z, (twin u z)^2) = 2*∑ x, (u x)^2 := by
  simp [Fintype.sum_prod_type,twin,two_mul,sum_add_distrib]

theorem slope_eq (k : Cell → ℝ) (a : Bool) (i : I ↪ Cell) (j : O ↪ Cell)
    (u : I → ℝ) (w : O → ℝ) :
    slope k a (lift i) (lift j) (twin u) (twin w) =
      4 * edgeSum (mix k) a i j u w := by
  simp only [slope,Fintype.sum_prod_type,edgeSum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [twin,pair_lift,difference,on_path,mix,← mul_sum,sum_sub_distrib]
  ring

theorem scaled (h : Top (1/2) η) (a : Bool)
    (i : I ↪ Cell) (j : O ↪ Cell) (u : I → ℝ) (w : O → ℝ) :
    4 * edgeSum (mix (kernel false (XY.phase Complex.I η))) a i j u w ≤
      4 * (Sharp.total η / 2) * (∑ x, (u x)^2) + ∑ y, (w y)^2 := by
  have he := bilinear h a (lift i) (lift j) (twin u) (twin w)
  rw [slope_eq,twin_norm,twin_norm] at he
  linarith only [he]

/-- The two orthogonal tests use disjoint edges and have a joint quadratic cost. -/
theorem infrared (h : Top (1/2) η) :
    Bound (mix (kernel false (XY.phase Complex.I η))) (Sharp.total η / 2) := by
  intro A B _ _ a i j u w
  let s := edgeSum (mix (kernel false (XY.phase Complex.I η))) a i j u w
  let y := ∑ x, (w x)^2
  have hy : 0 ≤ y := sum_nonneg fun _ _ => sq_nonneg _
  change s^2 ≤ _ * y
  by_cases hz : y = 0
  · have he (x) : w x = 0 := by
      have hh := (sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg (w z))).mp hz x (mem_univ _)
      exact eq_zero_of_pow_eq_zero hh
    simp [s,edgeSum,he,hz]
  have he := scaled h a i j (fun x => y*u x) (fun z => (2*s)*w z)
  have h1 : edgeSum (mix (kernel false (XY.phase Complex.I η))) a i j
      (fun x => y*u x) (fun z => 2*s*w z) = y*(2*s)*s := by
    conv_rhs => rhs; unfold s
    simp only [edgeSum,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h1] at he
  simp only [mul_pow,← mul_sum] at he
  change _ ≤ _ + _ * y at he
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hy (Ne.symm hz))
  linarith only [he]


end FrustratedXXZ.Slant
