module

public import XXZ.Sandwich

/-!
# Exact quadratic perturbation of an isotropic bond in the stable cone
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {S : Type} [Fintype S] {i j k : S}

open Disk
open scoped Matrix.Norms.Operator
variable {a b t s c r : ℝ} {P Q A : Op S}

theorem edge_pos (h : i ≠ j) (hr : 0 ≤ r) :
    Generates (changeBasis (r • edge i j)) := by
  have hh := edge_gen h hr (K := 2*r) (abs_of_nonneg (by positivity)).le
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),← smul_add,Complex.coe_smul] at hh
  exact hh

def tilted (i j : S) (r a : ℝ) :=
  (1 + (-a) • sx i) * (r • edge i j) * (1 + a • sx i)

theorem tilt_gen (h : i ≠ j) (hr : 0 ≤ r) (ha : |a| < 1) :
    Generates (changeBasis (tilted i j r a)) := by
  have ha' : 0 < 1-a^2 := by rw [← sq_abs]; nlinarith only [ha,abs_nonneg a]
  have he : (1+(-a) • sx i) * (1+a • sx i) = (1-a^2) • (1:Op S) := by
    simp only [add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,xx]
    module
  rw [tilted,basis_mul,basis_mul]
  apply sandwich (spin_clear i (by rwa [abs_neg])) (spin_clear _ ha) ha' _ (edge_pos h hr)
  rw [← basis_mul,he,← Complex.coe_smul,basis_smul,basis_one,Complex.coe_smul]

def perturbed (i j : S) (t s a : ℝ) :=
  t • edge i j + s • ((t*a) • jy i j) +
    s^2 • ((-4*t) • (sx i * edge i j * sx i))

theorem split_perturbation (h : i ≠ j) (t s a r : ℝ) :
    r • perturbed i j t s a = tilted i j (r*t*((2+a)/4)) (2*s) +
      tilted i j (r*t*((2-a)/4)) (-(2*s)) := by
  rw [perturbed,← comm_edge h]
  simp only [tilted,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm]
  module

theorem perturbed_gen (h : i ≠ j) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hs : |2*s| < 1) (ha : |a| ≤ 1) :
    Generates (changeBasis (r • perturbed i j t s a)) := by
  rw [split_perturbation h,basis_add]
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  apply Generates.add (tilt_gen h _ hs) (tilt_gen h _ (by rwa [abs_neg]))
  · exact mul_nonneg (mul_nonneg hr ht) (by linarith)
  exact mul_nonneg (mul_nonneg hr ht) (by linarith)

end Iso

end XY.Square.Pulse
