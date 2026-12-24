module

public import XXZ.UniformBudget

/-!
# Admissible static perturbations of the interacting Hamiltonian
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Disk Ray

variable {t K μ a b c : ℝ}

theorem base_self (t K μ : ℝ) : star (base t K μ) = base t K μ := by
  funext L
  exact (hamiltonian_hermitian t K μ L).neg

theorem spins_self : star spins = spins := by
  funext L
  change (∑ i : Site L, W i)ᴴ = _
  rw [conjTranspose_sum]
  exact sum_congr rfl (fun i _ => W_h i)

theorem base_add (t K μ a b c s : ℝ) :
    base t K μ + s • base a b c = base (t+s*a) (K+s*b) (μ+s*c) := by
  funext L
  simp only [base,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_neg,← neg_add,
    hamiltonian,← Complex.coe_smul,smul_add,smul_smul]
  congr 1
  rw [add_add_add_comm,← add_smul,Complex.ofReal_add,Complex.ofReal_mul,smul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  push_cast
  module
  simp

def lamp (a b c : ℝ) : Signal := fun z => base a b c + z • spins

def target (a b c : ℝ) : ℝ → BulkOp := fun x => base a b c + x • spins

theorem lamp_mode (a b c : ℝ) : ∃ B, Mode (lamp a b c) B := by
  have hh : Mode (fun _ => base a b c) (fun _ => 0) := by
    simpa using Mode.single (base_local a b c) (fun t => hasDerivAt_const t (1:ℂ))
  exact ⟨_,hh.add (Mode.single spins_local hasDerivAt_id')⟩

theorem lamp_sym (a b c : ℝ) (z : ℂ) : sym (lamp a b c z) = target a b c z.re := by
  rw [sym,lamp,target,star_add,base_self,star_smul,spins_self,Complex.star_def,
    add_add_add_comm,← add_smul,Complex.add_conj]
  simp only [← Complex.coe_smul]
  push_cast
  module

def Stays (t K a b : ℝ) :=
  ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ t+s^2*a ∧ |K+s^2*b| ≤ 2*(t+s^2*a)

theorem stays (ht : 0 < t) (hk : |K| < 2*t) (a b : ℝ) : Stays t K a b := by
  have h₁ : Continuous (fun s : ℝ => t+s^2*a) := by fun_prop
  have h₂ : Continuous (fun s : ℝ => |K+s^2*b|) := by fun_prop
  apply Eventually.filter_mono nhdsWithin_le_nhds
  have hp := h₁.continuousAt (x := 0) |>.eventually (lt_mem_nhds (by simpa))
  have hh := (h₂.continuousAt (x := 0)).eventually_lt
    ((continuous_const.mul h₁).continuousAt (x := 0)) (by simpa using hk)
  exact (hp.and hh).mono fun _ h => ⟨h.1.le,h.2.le⟩

theorem carrier (h : Stays t K a b) (μ c : ℝ) :
    Carrier (base t K μ) (lamp a b c) (target a b c) := by
  refine ⟨base_local _ _ _,base_self _ _ _,lamp_mode _ _ _,?_,lamp_sym _ _ _,?_,?_⟩
  · exact (Varies.const (base_local _ _ _)).add
      ((Varies.const spins_local).scale continuous_id)
  · intro x
    rw [lamp,star_add,base_self,star_smul,spins_self,Complex.star_def,Complex.conj_ofReal]
  filter_upwards [h] with s hs L z hz r hr
  rw [lamp,Pi.add_apply,Pi.smul_apply,smul_add (s^2),← add_assoc,
    show base t K μ L + s^2 • base a b c L = _ from congrFun (base_add t K μ a b c (s^2)) L,
    smul_add,basis_add]
  have hh := field_gen hs.1 hs.2 (μ+s^2*c) 0 hr L
  simp only [fieldOp,Complex.ofReal_zero,zero_smul,sub_zero,neg_smul,Complex.coe_smul] at hh
  apply Generates.add (by simpa only [base,Pi.neg_apply,smul_neg] using hh)
  rw [← Complex.coe_smul,← Complex.coe_smul (s^2),smul_smul,smul_smul,
    spins,smul_sum,basis_sum]
  apply Generates.sum
  intro i _
  apply W_gen
  change 0 < z.re at hz
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,sub_zero]
  positivity

end XY.Square.Pulse
