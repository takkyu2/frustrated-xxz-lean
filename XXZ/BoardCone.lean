module

public import XXZ.Evolution

/-!
# Two-spin disk stability along the easy axis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk


open Finset

theorem longitudinal {x y : ℂ} {a : ℝ} (ha : 1 ≤ a) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    (a:ℂ)+x+(1+a*x)*y ≠ 0 := by
  have hp : 0 < a := by linarith
  have hn : (a:ℂ)+x ≠ 0 := by
    intro he
    rw [show x = -(a:ℂ) from eq_neg_of_add_eq_zero_right he,norm_neg,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hx
    linarith
  apply linear_ne hn _ hy
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he : ‖(a:ℂ)+x‖^2 - ‖1+a*x‖^2 = (a^2-1)*(1-‖x‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im]
    ring
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg x]))

variable {X : Type} [Fintype X]

def Wsite (i : X) := Complex.I • (ladder i false - ladder i true)

theorem Wsite_amp {i j : X} (h : i ≠ j) (x y : X → ℂ) :
    amp (Wsite i * Wsite j) x y =
    (1-x i*y i) * (1-x j*y j) * ∏ k ∈ (univ.erase i).erase j, (1+x k*y k) := by
  have he (a b : Bool) := edge_factor h (unit a (!a)) (unit b (!b)) x y
  simp only [local_ladder,unit_form] at he
  simp only [Wsite,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,amp_smul,amp_sub,he,
    L,R,Bool.not_false,Bool.not_true,ite_false,ite_true,Bool.false_eq_true]
  ring_nf
  simp

theorem longitudinal_gen {i j : X} (h : i ≠ j) {c : ℝ} (hc : 0 ≤ c) :
    Generates (changeBasis ((c:ℂ) • (1 + Wsite i * Wsite j))) := by
  apply gen_amp
  filter_upwards [self_mem_nhdsWithin] with s hs x y hx hy
  change 0 < s at hs
  have h₀ : amp 1 x y = (1+x i*y i) * (1+x j*y j) *
      ∏ k ∈ (univ.erase i).erase j, (1+x k*y k) := by
    simpa only [put_one,one_mul,atSpin_one] using edge_factor h 1 1 x y
  have hu (i) : ‖x i*y i‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hy i).le).trans_lt (hx i)
  rw [amp_smul,amp_add,h₀,Wsite_amp h]
  convert mul_ne_zero (longitudinal (a := 1+2*s*c)
    (by nlinarith) (hu i) (hu j)) (spectators hx hy ((univ.erase i).erase j)) using 1
  push_cast
  ring

theorem Wsite_gen (i : X) {a : ℂ} (ha : 0 ≤ a.re) :
    Generates (changeBasis (a • Wsite i)) := by
  rw [Wsite,smul_smul,smul_sub,sub_eq_add_neg,← neg_smul,basis_add]
  exact (destroy_gen _ (by simpa using ha)).add (create_gen _ (by simpa using ha))

end XY.Square.Disk
