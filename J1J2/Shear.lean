module

public import J1J2.FeeLimit

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

variable {L n : ℕ} {x y r g K : ℝ} {p : Site L} {ω : State}

open Real intervalIntegral

variable {i j : ℕ} {F G : ℝ → ℝ → ℝ} {a b : ℝ}

theorem nu_shear (p : Site L) :
    nu (shear p) = cosP p false^2 + cosP p true^2 - 1 := by
  have ha (a b : Coord L) :
      ZMod.stdAddChar (a-b) = ZMod.stdAddChar a * conj (ZMod.stdAddChar b) := by
    simpa only [tone_axis,component,Bool.false_eq_true,ite_false,Prod.fst_sub] using
      sub_tone ((a,0) : Site L) (b,0) (project L (step false))
  have he (a : Bool) : sinP p a^2 = 1 - cosP p a^2 := by
    rw [sinP_eq,cosP_eq]
    linarith only [sin_sq_add_cos_sq (angle (component p a))]
  have hx := he false
  have hy := he true
  simp only [nu,shear,sinP,cosP,tone_axis,component,ite_false,ite_true,Bool.false_eq_true,
    AddChar.map_add_eq_mul,ha,Complex.mul_re,Complex.conj_re,Complex.conj_im] at hx hy ⊢
  linear_combination -(ZMod.stdAddChar p.2).im^2 * hx -
    (1-(ZMod.stdAddChar p.1).re^2) * hy

def grid (L : ℕ) (F : ℝ → ℝ → ℝ) :=
  (∑ p : Site L, F (cosP p false) (cosP p true))/volume L

theorem change_grid (h : Odd (L+3)) (F : ℝ → ℝ → ℝ) :
    (∑ p : Site L, F (gamma p) (nu p))/volume L =
      grid L fun u v => F (u*v) (u^2+v^2-1) := by
  rw [← (Equiv.ofBijective _ (shear_bijective h)).sum_comp
    (fun p : Site L => F (gamma p) (nu p))]
  simp only [Equiv.ofBijective_apply,gamma_shear,nu_shear,grid]

def coefficient (n : ℕ) : ℝ := if Even n then wallis n else 0

theorem power_integral (n : ℕ) :
    (∫ x in (0:ℝ)..1, cosGrid x ^ n) = coefficient n := by
  rw [quarter_avg (fun x => x^n) (by fun_prop),coefficient]
  split
  next h =>
    simp only [h.neg_pow,← two_mul,integral_const_mul,wallis]
    ring
  next h =>
    have hn := Nat.not_even_iff_odd.mp h
    simp [hn.neg_pow]

def Average (F : ℝ → ℝ → ℝ) (a : ℝ) := Tendsto (fun L => grid L F) atTop (𝓝 a)

theorem powers (i j : ℕ) : Average (fun u v => u^i*v^j) (coefficient i*coefficient j) := by
  have hl : Tendsto (fun L : ℕ => L+3) atTop atTop :=
    tendsto_atTop_mono (fun L => Nat.le_add_right L 3) tendsto_id
  have hh := grid2_limit (P:=ℝ) (fun _ x y => cosGrid x^i * cosGrid y^j)
    (by unfold cosGrid; fun_prop) (tendsto_const_nhds (x := (0:ℝ))) hl
  simp only [squareMean,integral_const_mul,integral_mul_const,power_integral] at hh
  unfold Average
  convert hh using 1
  funext L
  rw [grid,grid2_sum]
  simp only [cosP_eq,angle_posGrid,component,Bool.false_eq_true,ite_false,ite_true,cosGrid]

theorem Average.congr (h : Average F a) (hf : ∀ u v, F u v = G u v) (ha : a = b) :
    Average G b := (funext (fun u => funext (hf u)) : F = G) ▸ ha ▸ h

theorem Average.add (h : Average F a) (g : Average G b) :
    Average (fun u v => F u v+G u v) (a+b) := by
  simpa only [Average,grid,sum_add_distrib,add_div] using
    (show Tendsto _ _ (𝓝 a) from h).add (show Tendsto _ _ (𝓝 b) from g)

theorem Average.scale (h : Average F a) (b : ℝ) :
    Average (fun u v => b*F u v) (b*a) := by
  simpa only [Average,grid,← mul_sum,mul_div_assoc] using
    (show Tendsto _ _ (𝓝 a) from h).const_mul b

end TorusFee
end FrustratedXXZ
