module

public import J1J2.SpinGround
public import J1J2.Bragg

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace SpinHamiltonian

open TorusWindow
open scoped ComplexOrder

variable {L : ℕ} {g K : ℝ} {ψ : Wave (Site L)} {x y : Site L}

theorem expectation {a : ℝ} (hm : mass ψ = 1)
    (h : matrix L g K *ᵥ ψ = (a:ℂ) • ψ) : torusEnergy (1/2) K g ψ = a := by
  have hs := ev_one ψ
  rw [hm,Complex.ofReal_one,ev,one_mulVec] at hs
  have hh : ev ψ (matrix L g K) = (a:ℂ) := by
    rw [ev,h]
    simp only [Pi.smul_apply,smul_eq_mul]
    calc
      _ = (a:ℂ) * ∑ σ, conj (ψ σ) * ψ σ := by
        rw [mul_sum]
        exact sum_congr rfl fun σ _ => by ring
      _ = (a:ℂ) := by rw [hs,mul_one]
  rw [← energy,hh,Complex.ofReal_re]

def floor (L : ℕ) (g K : ℝ) :=
  sInf {a : ℝ | ∃ ψ : Wave (Site L), mass ψ = 1 ∧ matrix L g K *ᵥ ψ = (a:ℂ) • ψ}

theorem least (he : Even (L+3)) (g K : ℝ) :
    IsLeast {a : ℝ | ∃ ψ : Wave (Site L), mass ψ = 1 ∧
      matrix L g K *ᵥ ψ = (a:ℂ) • ψ} (level L g K) := by
  obtain ⟨φ,hφ⟩ := vector he g K
  refine ⟨⟨φ,hφ.1,(iff_eigen he hφ.1).mp hφ⟩,?_⟩
  rintro a ⟨ξ,hm,hh⟩
  exact (lower he g K hm).trans_eq (expectation hm hh)

theorem density (he : Even (L+3)) (g K : ℝ) : floor L g K / volume L = boxMin (1/2) K g L := by
  rw [floor, (least he g K).csInf_eq, level, mul_div_cancel_right₀ _ (volume_pos L).ne']

theorem thermodynamic (g K : ℝ) {N : ℕ → ℕ} (hg : Tendsto N atTop atTop)
    (he : ∀ n, Even (N n+3)) :
    Tendsto (fun n => floor (N n) g K / volume (N n)) atTop (𝓝 (energyDensity g K)) :=
  ((physical_thermodynamic g K).comp hg).congr fun n => (density (he n) g K).symm

end SpinHamiltonian
end FrustratedXXZ
