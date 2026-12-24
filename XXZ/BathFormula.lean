module

public import XXZ.BathDiagonal

/-!
# An explicit rational family of pressure lower bounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X} {B : Frame}

theorem variational (B : Frame) (hv : B.v = 2*t)
    (hc : (B.u = 2*t ∧ B.w = K) ∨ (B.u = K ∧ B.w = 2*t)) (s : ℝ) :
    K/2 + profit B s / denom s ≤ pressure t K (2*K) := by
  let z : ℂ := ((Real.sqrt (denom s))⁻¹ : ℝ)
  have hd : 0 < denom s := by unfold denom; positivity
  have hz : ‖z‖^2 = (denom s)⁻¹ := by
    simp [z, Real.sqrt_nonneg,abs_of_nonneg,inv_pow,Real.sq_sqrt hd.le]
  have hm : mass (z • state s) = 1 := by
    rw [mass_smul,hz,state_mass,inv_mul_cancel₀ hd.ne']
  apply bound B hv hc hm
  intro p
  rw [← star B s p]
  simp only [graft,due,obs,point,ev_scale,hz,Complex.real_smul,Complex.re_ofReal_mul]
  exact le_of_eq (by ring)

def formula (u v w r : ℝ) :=
  (2*r*(1-3*r^2)*(u+v)+w*((1-6*r^2)^2+r^2))/(2*(1+r^2))

def optimum (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hr : 0 < r) : Frame :=
  ⟨u,v,w,1-6*r^2,√(1-3*r^2),r,hu,hv,hw,hr⟩

theorem optimize (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hr : 0 < r)
    (hs : 3*r^2 < 1) :
    let B := optimum hu hv hw hr
    profit B (r/B.c) / denom (r/B.c) = formula u v w r := by
  have h : 0 < 1-3*r^2 := by linarith
  have he : √(1-3*r^2)^2 = 1-3*r^2 := Real.sq_sqrt h.le
  have hp : 0 < √(1-3*r^2) := by positivity
  dsimp only [profit,denom,formula,optimum]
  rw [div_pow,he,show 2*√(1-3*r^2)*(u+v)*(r/√(1-3*r^2)) = 2*(u+v)*r by field_simp]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  have heq := mul_inv_cancel₀ h.ne'
  field_simp [h.ne']
  linear_combination -((u+v)*(r+12*r^3+3*r^5) + w*(12*r^2-72*r^4-36*r^6)) * heq

theorem axis (ht : 0 ≤ t) (hk : 0 ≤ K) (hr : 0 < r) (hs : 3*r^2 < 1) :
    K/2 + formula (2*t) (2*t) K r ≤ pressure t K (2*K) := by
  have hp : 0 ≤ 2*t := by positivity
  rw [← optimize hp hp hk hr hs]
  exact variational (t:=t) (K:=K) (optimum hp hp hk hr) rfl (Or.inl ⟨rfl,rfl⟩) _

theorem plane (ht : 0 ≤ t) (hk : 0 ≤ K) (hr : 0 < r) (hs : 3*r^2 < 1) :
    K/2 + formula K (2*t) (2*t) r ≤ pressure t K (2*K) := by
  have hp : 0 ≤ 2*t := by positivity
  rw [← optimize hk hp hp hr hs]
  exact variational (t:=t) (K:=K) (optimum hk hp hp hr) rfl (Or.inr ⟨rfl,rfl⟩) _

end XY.Square.Bath
