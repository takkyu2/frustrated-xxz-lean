module

public import XXZ.Sections

/-!
# A comparison of logarithmic derivatives of a real stable bivariate polynomial
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper

open Complex Polynomial

variable {F : ℂ → ℂ → ℂ} {k n : ℕ}

def dx (F : ℂ → ℂ → ℂ) (x y : ℂ) := deriv (fun v => F v y) x
def dy (F : ℂ → ℂ → ℂ) (x y : ℂ) := deriv (F x) y

structure Pair (k n : ℕ) (F : ℂ → ℂ → ℂ) : Prop where
  left : ∀ y, Deg k (fun x => F x y)
  right : ∀ x, Deg n (F x)
  regular : OpenPair F
  real : ∀ a b : ℝ, (F a b).im = 0
  origin : F 0 0 = 1

namespace Pair

theorem exchange (h : Pair k n F) : Pair n k (fun x y => F y x) :=
  ⟨h.right,h.left,h.regular.symm,fun a b => h.real b a,h.origin⟩

theorem mixed (h : Pair k n F) (x : ℂ) :
    Deg n (dx F x) ∧ ∀ y, deriv (dx F x) y = dx (dy F) x y := by
  let b (i : ℕ) := piece k 0 i
  let s := Finset.range (k+1)
  have he (u v : ℂ) : F u v = ∑ i ∈ s, F (node 0 i) v * (b i).eval u :=
    (h.left v).interpolate_fn _
  have e₁ : dx F x = fun v => ∑ i ∈ s, F (node 0 i) v * (derivative (b i)).eval x := by
    funext v
    have hh (i) (_ : i ∈ s) : HasDerivAt (fun u => F (node 0 i) v * (b i).eval u)
        (F (node 0 i) v * (derivative (b i)).eval x) x :=
      ((b i).hasDerivAt x).const_mul _
    unfold dx
    rw [funext (fun u => he u v)]
    exact (HasDerivAt.fun_sum hh).deriv
  rw [e₁]
  refine ⟨Deg.sum _ _ fun i _ => (h.right _).mul_const _,?_⟩
  intro y
  have e₂ : (fun u => dy F u y) =
      fun u => ∑ i ∈ s, dy F (node 0 i) y * (b i).eval u := by
    funext u
    unfold dy
    rw [show F u = _ from funext (he u)]
    exact (HasDerivAt.fun_sum (u := s) fun i _ =>
      ((h.right (node 0 i)).diff y).hasDerivAt.mul_const ((b i).eval u)).deriv
  have hu := (HasDerivAt.fun_sum (u := s) fun i _ =>
      ((h.right (node 0 i)).diff y).hasDerivAt.mul_const ((derivative (b i)).eval x)).deriv
  have hv := (HasDerivAt.fun_sum (u := s) fun i _ =>
      ((b i).hasDerivAt x).const_mul (dy F (node 0 i) y)).deriv
  rw [hu,dx,e₂,hv]
  rfl

theorem deg_y (h : Pair k n F) (y : ℂ) : Deg k (fun x => dy F x y) :=
  (h.exchange.mixed y).1

theorem nz_left (h : Pair k n F) {x : ℂ} (hx : 0 < x.im) : F x 0 ≠ 0 := by
  simpa using h.regular.symm.boundary h.right h.left 0 (by simp [h.origin]) hx

theorem along (h : Pair k n F) (a : ℝ) (ha : F a 0 ≠ 0) {y : ℂ} (hy : 0 < y.im) :
    F a y ≠ 0 := h.regular.boundary h.left h.right a ha hy

theorem anti_x (h : Pair k n F) (a : ℝ) (ha : F a 0 ≠ 0)
    (y : ℂ) (hy : 0 < y.im) : (dx F a y / F a y).im ≤ 0 :=
  (h.left _).anti (fun x hx => h.regular x y hx hy) (by simp) (h.along a ha hy)

theorem real_x (h : Pair k n F) (a : ℝ) : (dx F a 0 / F a 0).im = 0 := by
  have ht (x : ℝ) : (F x 0).im = 0 := by simpa using h.real x 0
  have hx : (dx F a 0).im = 0 := (h.left 0).real_deriv ht a
  rw [div_im,hx,ht]
  ring

def cross (F : ℂ → ℂ → ℂ) (x : ℂ) :=
  dx (dy F) x 0 * F x 0 - dx F x 0 * dy F x 0

theorem at_x (h : Pair k n F) (a : ℝ) (ha : F a 0 ≠ 0) :
    HasDerivAt (fun y => dx F a y / F a y) (cross F a / (F a 0)^2) (0:ℂ) := by
  have he := (((h.mixed a).1.diff 0).hasDerivAt.div ((h.right a).diff 0).hasDerivAt ha)
  rw [(h.mixed a).2] at he
  exact he

theorem variation (h : Pair k n F) (a : ℝ) (ha : F a 0 ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    ‖dx F a z / F a z - dx F a 0 / F a 0‖ ≤
      ‖z‖^2 / z.im * ‖cross F a / (F a 0)^2‖ :=
  julia (((h.mixed a).1.diff.differentiableOn).fun_div
    (h.right a).diff.differentiableOn (fun _ hy => h.along a ha hy))
    (h.anti_x a ha) (h.at_x a ha) (h.real_x a) hz

theorem cross_exchange (h : Pair k n F) :
    cross (fun x y => F y x) 0 = cross F 0 := by
  have he : dx (dy (fun x y => F y x)) 0 0 = dx (dy F) 0 0 := (h.mixed 0).2 0
  rw [cross,he,cross,mul_comm (dx (fun x y => F y x) 0 0)]
  rfl

theorem negative (h : Pair k n F) : (cross F 0).re ≤ 0 := by
  have ha : F (↑(0:ℝ)) 0 ≠ 0 := by simp [h.origin]
  have hh := slope_nonpos (h.at_x 0 ha) (h.real_x 0) (h.anti_x 0 ha)
  simpa [h.origin] using hh

def residual (F : ℂ → ℂ → ℂ) (x : ℂ) := dy F x 0 - dy F 0 0 * F x 0

theorem residual_bound (h : Pair k n F) {x : ℂ} (hx : 0 < x.im) :
    ‖residual F x‖ ≤ (‖x‖^2 / x.im * ‖cross F 0‖) * ‖F x 0‖ := by
  have hv := h.exchange.variation 0 (by simp [h.origin]) hx
  rw [ofReal_zero,h.cross_exchange] at hv
  change ‖dy F x 0 / F x 0 - dy F 0 0 / F 0 0‖ ≤ _ * ‖cross F 0 / (F 0 0)^2‖ at hv
  rw [h.origin,div_one,one_pow,div_one] at hv
  have hu := mul_le_mul_of_nonneg_right hv (norm_nonneg (F x 0))
  rw [← norm_mul,sub_mul,div_mul_cancel₀ _ (h.nz_left hx)] at hu
  exact hu

end Pair

end XY.Square.Upper
