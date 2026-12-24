module

public import J1J2.StencilRound

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Stencil

open TorusFee TorusFee.Harmonic

variable {r n m w : ℕ} {B t : ℤ}

variable {width : ℕ} {a b : Stacks} {c : Samples} {s : ℝ} {ω : State}

open Token

variable {K g x y z a₀ b₀ c₀ d₀ e₀ f₀ : ℝ} {u : ℤ} {p : Bank}


structure Fee where
  X : ℤ
  Y : ℤ
  Z : ℤ
  P : ℤ
  B : ℤ
  H : ℤ

namespace Fee

def bill (j : Fee) (K g c d e f : ℝ) :=
  paid K g c d e f (j.X/100000000) (j.Y/100000000) (j.Z/100000000)
    (j.P/100000000) (j.B/100000000) (j.H/100000000)

theorem product {x y : ℝ} (hx : |x| ≤ 1) (hy : Close y u) :
    x*y ≤ x*((u:ℝ)/100000000) + 1/10000000 ∧
    x*((u:ℝ)/100000000) ≤ x*y + 1/10000000 := by
  have he := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at he
  constructor <;> linarith only [he]

theorem price {j : Fee} {X Y Z P B H : ℝ}
    (hx : Close X j.X) (hy : Close Y j.Y) (hz : Close Z j.Z)
    (hp : Close P j.P) (hb : Close B j.B) (hh : Close H j.H)
    (hk : 0 ≤ K) (hk' : K ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1/3)
    (hc : |c₀| ≤ 1/4) (hd : |d₀| ≤ 1/4) (he : |e₀| ≤ 1/4) (hf : |f₀| ≤ 1/4) :
    paid K g c₀ d₀ e₀ f₀ X Y Z P B H ≤ bill j K g c₀ d₀ e₀ f₀ + 0.000002 := by
  have bound {x y : ℝ} (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4) :
      |x+K*y| ≤ 1/2 := by
    have h := abs_add_le x (K*y)
    rw [abs_mul,abs_of_nonneg hk] at h
    linarith only [h,hx,mul_le_mul hk' hy (abs_nonneg _) (by norm_num)]
  have small {x : ℝ} (hx : |x| ≤ 1/2) : |g*x| ≤ 1/2 := by
    rw [abs_mul,abs_of_nonneg hg]
    linarith only [mul_le_mul hg' hx (abs_nonneg _) (by norm_num)]
  have h1 := product (show |c₀+K*d₀-g*(e₀+K*f₀)| ≤ 1 by
    linarith only [abs_sub (c₀+K*d₀) (g*(e₀+K*f₀)),bound hc hd,small (bound he hf)]) hx
  have h2 := product (show |d₀+K*c₀| ≤ 1 by linarith only [bound hd hc]) hy
  have h3 := product (show |g*(f₀+K*e₀)| ≤ 1 by linarith only [small (bound hf he)]) hz
  have h4 := product (by norm_num : |(1:ℝ)| ≤ 1) hp
  have h5 := product (show |g| ≤ 1 by rw [abs_of_nonneg hg]; linarith) hb
  have h6 := product (show |g^2| ≤ 1 by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith only [hg,hg']) hh
  have hv : (P-g*B-g^2*H)/(1-2*g) ≤
      (j.P/100000000-g*(j.B/100000000)-g^2*(j.H/100000000))/(1-2*g) + 0.000001 := by
    rw [add_comm _ (0.000001:ℝ),← sub_le_iff_le_add,← sub_div,div_le_iff₀ (by linarith only [hg'])]
    linarith only [h4,h5,h6,hg']
  unfold bill paid
  linarith only [h1,h2,h3,hv]

end Fee

end Stencil
end FrustratedXXZ
