module

public import XXZ.WardSum
public import XY.TrialState

/-!
# Inhomogeneous real transverse sources in the full periodic box
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Profile

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {L : ℕ}
variable {t K μ E β h r s : ℝ} {f g u : Site L → ℝ}
variable {φ ψ : Wave (Site L)}


def field (u : X → ℝ) : Op X := ∑ i, (u i:ℂ) • pauliX i

def tilted (t K μ : ℝ) (f : Site L → ℝ) : Op (Site L) := hamiltonian t K μ L - field f

def gap (t K μ : ℝ) (f : Site L → ℝ) (E : ℝ) : Op (Site L) := tilted t K μ f - (E:ℂ) • 1

structure Base (t K μ : ℝ) (f : Site L → ℝ) (E : ℝ) (φ : Wave (Site L)) : Prop where
  unit : mass φ = 1
  zero : gap t K μ f E *ᵥ φ = 0
  lower : ∀ v, 0 ≤ (ev v (gap t K μ f E)).re

theorem constant_field (X : Type) [Fintype X] (h : ℝ) :
    field (fun _ : X => h) = (h:ℂ) • XY.transverse X := by
  simp only [field,XY.transverse,smul_sum,pauliX,ladder_adj,Bool.not_false]

theorem field_h (f : X → ℝ) : (field f).IsHermitian := by
  simp only [IsHermitian,field,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,x_adj]

theorem tilt_h (t K μ : ℝ) (f : Site L → ℝ) : (tilted t K μ f).IsHermitian :=
  (hamiltonian_hermitian ..).sub (field_h f)

theorem gap_h (t K μ : ℝ) (f : Site L → ℝ) (E : ℝ) : (gap t K μ f E).IsHermitian :=
  (tilt_h ..).sub (by simp [IsHermitian])

theorem field_value (v : Wave X) (u : X → ℝ) :
    (ev v (field u)).re = ∑ i, u i * (ev v (pauliX i)).re := by
  simp only [field,ev_sum,ev_smul,Complex.re_sum,Complex.re_ofReal_mul]

theorem gap_energy (v : Wave (Site L)) (t K μ : ℝ) (f : Site L → ℝ) (E : ℝ) :
    (ev v (gap t K μ f E)).re =
      energy t K μ L v - (∑ i, f i * (ev v (pauliX i)).re) - E*mass v := by
  rw [gap,tilted,ev_sub,ev_sub,ev_smul,ev_one,Complex.sub_re,Complex.sub_re,
    Complex.re_ofReal_mul,Complex.ofReal_re,field_value]
  rfl

theorem base_exists (t K μ : ℝ) (f : Site L → ℝ) : ∃ E φ, Base t K μ f E φ := by
  let A := tilt_h t K μ f
  obtain ⟨i,_,hi⟩ := exists_min_image univ A.eigenvalues univ_nonempty
  refine ⟨A.eigenvalues i,mode A i,mode_unit A i,?_,?_⟩
  · rw [gap,Matrix.sub_mulVec,mode_vector A,Matrix.smul_mulVec,Matrix.one_mulVec,sub_self]
  intro v
  rw [gap,resolve_shift A,resolve_ev]
  exact sum_nonneg fun j hj => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hi j hj))

theorem Base.ev_zero (hg : Base t K μ f E φ) : ev φ (gap t K μ f E) = 0 := by
  rw [← br_ev,hg.zero,br_zero]

theorem Base.nonneg (hg : Base t K μ f E φ) (i) : 0 ≤ (gap_h t K μ f E).eigenvalues i := by
  have hh := hg.lower (mode (gap_h t K μ f E) i)
  rw [← br_ev,mode_vector,br_smul,br_self,mode_unit,Complex.ofReal_one,mul_one,
    Complex.ofReal_re] at hh
  exact hh

theorem mod_x (v : Wave X) (x : X) : (ev v (pauliX x)).re ≤ (ev (modulus v) (pauliX x)).re := by
  have he (b : Bool) : (ev v (ladder x b)).re ≤ (ev (modulus v) (ladder x b)).re := by
    rw [ev,ev,Complex.re_sum,Complex.re_sum]
    refine sum_le_sum fun σ _ => ?_
    rw [ladder_apply,ladder_apply]
    split
    · simpa [modulus,norm_mul] using
        Complex.re_le_norm (conj (v σ) * v (Function.update σ x (!b)))
    simp
  rw [pauliX,ev_add,ev_add,Complex.add_re,Complex.add_re]
  exact add_le_add (he _) (he _)

theorem Base.mod (hg : Base t K μ f E φ) (ht : 0 ≤ t) (hf : ∀ i, 0 ≤ f i) :
    Base t K μ f E (modulus φ) := by
  refine ⟨(mass_modulus _).trans hg.unit,?_,hg.lower⟩
  apply (quadratic_kernel (ev_real_le_posSemidef (gap_h ..) hg.lower)).mp
  refine le_antisymm (le_trans ?_ (le_of_eq (congrArg Complex.re hg.ev_zero))) (hg.lower _)
  rw [gap_energy,gap_energy,mass_modulus]
  exact sub_le_sub (sub_le_sub (energy_modulus ht _ _ _ _)
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mod_x _ i) (hf i))) le_rfl

end XY.Square.Profile
