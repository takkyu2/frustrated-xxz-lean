module

public import J1J2.SquareRead

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

variable {L n : ℕ} {x y r g K : ℝ} {p : Site L} {ω : State}

open Sharp

def adjust (g x y : ℝ) := (1-g*(1-2*x+y)/2)/(1-2*g)

theorem adjust_price (hg : 0 ≤ g) (hu : g < 1/2) :
    Price g (1/(1-2*g)) (adjust g) := by
  intro L p
  have h : 0 < 1-2*g := by linarith
  have hw : nu p ≤ 1 := (nu_bounds p).2.trans (by
    nlinarith only [gamma_lo p,gamma_hi p])
  have hb : 0 ≤ 1-2*gamma p+nu p := by linarith only [(nu_bounds p).1]
  have ht : 1-2*gamma p+nu p ≤ 4 := by linarith only [hw,gamma_lo p]
  have hd : stiffness g (gamma p) (nu p) ≤ 2 := by
    unfold stiffness
    linarith only [gamma_lo p,mul_nonneg hg (sub_nonneg.mpr hw)]
  unfold adjust
  have hz := mul_nonneg hg hb
  refine ⟨div_nonneg (by linarith only [mul_le_mul_of_nonneg_left ht hg,h]) h.le,
    div_le_div_of_nonneg_right (by linarith only [hz]) h.le,?_⟩
  rw [← mul_div_assoc,le_div_iff₀ h]
  have hc := mul_le_mul_of_nonneg_left hd hz
  unfold stiffness at *
  linarith only [hc]

/-- The anisotropic second moment and the price use only three grid averages. -/
def bill (K g r c d e f X Y Z : ℝ) :=
  (c+K*d-g*(e+K*f))*X + (d+K*c)*Y + g*(f+K*e)*Z +
    r^2*(X - g*(X-2*Y+Z)/2)/(1-2*g)

def view (n : ℕ) (s : Slot) := amount s (2*n+1)

theorem view_eq (n : ℕ) :
    view n .constant = value (2*n+1) mass0 ∧
    view n .first = value (2*n+1) (fun j => mass0 (j+1)) ∧
    view n .diagonal = value (2*n+1) mass2 := by
  unfold view amount value
  refine ⟨?_,?_,?_⟩ <;> apply sum_congr rfl <;> intro i _ <;> rw [unit_eq]

def billAt (n : ℕ) (ω : State) (K g r : ℝ) :=
  bill K g r (cNN ω) (dNN ω) (cDiag ω) (dDiag ω)
    (view n .constant) (view n .first) (2*view n .diagonal-view n .constant)

/-- The numerical information enters only through three moments of the window. -/
theorem priced_limit (W : ℝ → ℝ → ℝ) (X Y D : ℝ) (hb : Balanced ω) (K g r : ℝ) (n : ℕ)
    (hp : ∀ a b d, Average (fun u v => W (u*v) (u^2+v^2-1) * (poly (2*n) (u*v) *
      (a+b*(u*v)+d*(u^2+v^2-1)))) ((a-d)*X+b*Y+2*d*D)) :
    Tendsto (fun i => integral n (2*i) W (adjust g) ω K g r)
      atTop (𝓝 (bill K g r (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) X Y (2*D-X))) := by
  let a := cNN ω + K*dNN ω - g*(cDiag ω+K*dDiag ω) + r^2*(1-g/2)/(1-2*g)
  let b := dNN ω + K*cNN ω + r^2*g/(1-2*g)
  let d := g*(dDiag ω+K*cDiag ω) - r^2*g/2/(1-2*g)
  let F := fun x y => W x y * (poly (2*n) x * (radial ω K g x y + r^2*adjust g x y))
  have hi : Average (fun u v => F (u*v) (u^2+v^2-1)) (bill K g r (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) X Y (2*D-X)) := by
    apply (hp a b d).congr
    · intro u v
      dsimp only [F]
      rw [radial_eq hb]
      congr 2
      unfold costScalar adjust a b d
      ring
    unfold bill a b d
    ring
  have ht : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by simp only [id]; omega) tendsto_id
  exact (hi.comp ht).congr fun i => (change_grid
    (L:=2*i) (show Odd (2*i+3) from ⟨i+1,by omega⟩) F).symm


theorem adjusted_limit (hb : Balanced ω) (K g r : ℝ) (n : ℕ) :
    Tendsto (fun i => integral n (2*i) square (adjust g) ω K g r)
      atTop (𝓝 (billAt n ω K g r)) := by
  apply priced_limit _ _ _ _ hb
  rw [(view_eq n).1,(view_eq n).2.1,(view_eq n).2.2]
  exact polynomial (2*n)

end TorusFee
end FrustratedXXZ
