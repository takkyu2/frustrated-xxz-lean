module

public import J1J2.SpinHamiltonian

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

def level (L : ℕ) (g K : ℝ) : ℝ := boxMin (1/2) K g L * volume L

theorem value (he : Even (L+3)) (h : TorusGround (1/2) K g ψ) :
    level L g K = torusEnergy (1/2) K g ψ := by
  rw [level,← h.average he,average_physical h.1,div_mul_cancel₀ _ (volume_pos L).ne']

theorem vector (he : Even (L+3)) (g K : ℝ) : ∃ ψ : Wave (Site L), TorusGround (1/2) K g ψ := by
  obtain ⟨ψ,hψ⟩ := ground_exists (1/2) K g L
  exact ⟨_,hψ.physical he⟩

theorem lower (he : Even (L+3)) (g K : ℝ) (hm : mass ψ = 1) :
    level L g K ≤ torusEnergy (1/2) K g ψ := by
  obtain ⟨φ,hφ⟩ := vector he g K
  exact (value he hφ).trans_le (hφ.2 _ hm)

theorem psd (he : Even (L+3)) (g K : ℝ) :
    (matrix L g K - (level L g K:ℂ) • (1 : Op (Site L))).PosSemidef := by
  apply ev_real_le_posSemidef
  · simp only [IsHermitian,conjTranspose_sub,conjTranspose_smul,(hermitian L g K).eq,
      conjTranspose_one,Complex.star_def,Complex.conj_ofReal]
  apply Lower.normalize
  intro φ hm
  rw [ev_sub,ev_smul,ev_one,hm,Complex.ofReal_one,mul_one,
    Complex.sub_re,energy,Complex.ofReal_re]
  exact sub_nonneg.mpr (lower he g K hm)

theorem iff_eigen (he : Even (L+3)) (hm : mass ψ = 1) :
    TorusGround (1/2) K g ψ ↔ matrix L g K *ᵥ ψ = (level L g K:ℂ) • ψ := by
  have ht := quadratic_kernel (psd he g K) (φ:=ψ)
  rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at ht
  rw [← ht,
    ev_sub,ev_smul,ev_one,hm,Complex.ofReal_one,mul_one,
    Complex.sub_re,energy,Complex.ofReal_re,sub_eq_zero]
  exact ⟨fun h => (value he h).symm,fun h =>
    ⟨hm,fun _ hv => h.trans_le (lower he g K hv)⟩⟩

end SpinHamiltonian
end FrustratedXXZ
