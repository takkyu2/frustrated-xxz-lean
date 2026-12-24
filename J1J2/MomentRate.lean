module

public import J1J2.MomentSums
public import J1J2.Adjusted

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Moment

open Real

variable {i j n : ℕ}

open Sharp

variable {x y g : ℝ}

def test (x : ℝ) := 17/10 + (3/2)*x
def base (x y : ℝ) := (1-2*x+y)*(2*test x-(1-x)*(test x)^2)
def boost (x y : ℝ) := (1-2*x+y)*(1-y)*(test x)^2
def rate (g x y : ℝ) := (1-g*base x y-g^2*boost x y)/(1-2*g)

theorem identity (g x y : ℝ) :
    stiffness g x y * (1-g*base x y-g^2*boost x y) - (1-2*g)*(1-x) =
    g*(1-2*x+y)*(1-stiffness g x y*test x)^2 := by
  unfold base boost stiffness
  ring

theorem rate_price (hg : 0 ≤ g) (hu : g < 1/2) : Price g (1/(1-2*g)) (rate g) := by
  intro L p
  have hh : 0 < 1-2*g := by linarith
  let x := gamma p
  let y := nu p
  have hx : -1 ≤ x := gamma_lo p
  have hx' : x ≤ 1 := gamma_hi p
  have hy : y ≤ 1 := (nu_bounds p).2.trans (by nlinarith only [gamma_lo p,gamma_hi p])
  have hp : 0 ≤ 1-2*x+y := by unfold x y; linarith only [(nu_bounds p).1]
  have ht : 0 ≤ test x := by unfold test; linarith
  have ht' : 0 ≤ 2*test x - (1-x)*(test x)^2 := by
    have ha : 0 ≤ 2 - (1-x)*test x := by
      unfold test
      linarith only [sq_nonneg (15*x+1)]
    linarith only [mul_nonneg ht ha]
  have h1 : 0 ≤ g*base x y := mul_nonneg hg (mul_nonneg hp ht')
  have h2 : 0 ≤ g^2*boost x y :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hy)) (sq_nonneg _))
  have hr : 1-x ≤ stiffness g x y * rate g x y := by
    rw [rate,← mul_div_assoc,le_div_iff₀ hh,mul_comm]
    exact sub_nonneg.mp ((identity g x y).symm ▸
      mul_nonneg (mul_nonneg hg hp) (sq_nonneg (1-stiffness g x y*test x)))
  refine ⟨?_,div_le_div_of_nonneg_right
    (show 1-g*base x y-g^2*boost x y ≤ 1 by linarith) hh.le,hr⟩
  change 0 ≤ rate g x y
  rcases hx'.eq_or_lt with he | he
  · have hv : y=1 := by linarith
    unfold rate base boost
    rw [he,hv]
    norm_num
    exact sub_nonneg.mp hh.le
  have hh' : 0 < 1-x := sub_pos.mpr he
  exact (pos_of_mul_pos_right (hh'.trans_le hr)
    ((mul_pos hh hh').le.trans (stiff_lower hg p))).le

end TorusFee.Moment
end FrustratedXXZ
