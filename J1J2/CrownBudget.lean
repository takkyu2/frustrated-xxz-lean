module

public import J1J2.CrownRecord
public import J1J2.CrownMoments
public import J1J2.DoubleBound
public import J1J2.QuadBudget

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Crown

open TorusFee TorusFee.Moment Sharp Octet

variable {ω : State} {K g r c d e f x y Q : ℝ}

def net (K g c d e f : ℝ) :=
  0.28286271*(c+K*d-g*(e+K*f)) + 0.23566516*(d+K*c) +
    0.21827995*g*(f+K*e) + 0.0000002

def premium (g : ℝ) := 0.28286271-0.02259783*g-0.04953463*g^2

theorem adjust {a A b : ℝ} (hb : |b| ≤ 1) (ha : |a-A| ≤ 0.00000006) :
    b*a ≤ b*A+0.00000006 := by
  have ht := mul_le_mul hb ha (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul,abs_le] at ht
  linarith only [ht.2]

theorem cap_mul {u v : ℝ} (h : 0 ≤ u) (hl : u ≤ 1) (hv : |v| ≤ 1/4) :
    |u*v| ≤ 1/4 := by
  rw [abs_mul,abs_of_nonneg h]
  exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans (by simpa using hv)

theorem cap_pair {u v : ℝ} (h : 0 ≤ g) (hl : g ≤ 1/2) (hu : |u| ≤ 1/4) (hv : |v| ≤ 1/4) :
    |g*(u+v)| ≤ 1/4 := by
  rw [abs_mul,abs_of_nonneg h]
  have ht := (abs_add_le u v).trans (add_le_add hu hv)
  exact (mul_le_mul hl ht (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem cost_bound (h : Quad.Bounded c d e f) (hk : 0 ≤ K) (hu : K ≤ 1)
    (hg : 0 ≤ g) (hl : g < 1/2) (r : ℝ) :
    Moment.total K g r c d e f primary first side improve second ≤
      net K g c d e f + r^2*premium g/(1-2*g) := by
  have p := cap_mul hk hu h.hd
  have q := cap_pair hg hl.le h.he (cap_mul hk hu h.hf)
  have hi : |c+K*d-g*(e+K*f)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h.hc,abs_le.mp p,abs_le.mp q]
  have hj : |d+K*c| ≤ 1 :=
    (abs_add_le _ _).trans ((add_le_add h.hd (cap_mul hk hu h.hc)).trans (by norm_num))
  have hk' : |g*(f+K*e)| ≤ 1 :=
    (cap_pair hg hl.le h.hf (cap_mul hk hu h.he)).trans (by norm_num)
  unfold Moment.total
  apply add_le_add
  · have a := adjust (a:=primary) (A:=0.28286271) hi
      (by rw [abs_le]; constructor <;> linarith only [primary_bound])
    have b := adjust (a:=first) (A:=0.23566516) hj
      (by rw [abs_le]; constructor <;> linarith only [first_bound])
    have p' := adjust (a:=side) (A:=0.21827995) hk'
      (by rw [abs_le]; constructor <;> linarith only [side_bound])
    unfold net
    linarith only [a,b,p']
  apply div_le_div_of_nonneg_right _ (by linarith only [hl])
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold premium
  linarith only [primary_bound.2,mul_le_mul_of_nonneg_left improve_bound.1 hg,
    mul_le_mul_of_nonneg_left second_bound.1 (sq_nonneg g),hg,sq_nonneg g]

end Crown
end FrustratedXXZ
