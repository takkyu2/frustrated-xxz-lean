module

public import J1J2.TorusCost
public import J1J2.Torus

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

def axisY (x : Site L) := (-Complex.I) • Instrument.skewY x

/-- Physical two-site XXZ bond operator S_x^x S_y^x + S_x^y S_y^y + K S_x^z S_y^z in the unrotated spin basis. -/
def interaction (K : ℝ) (x y : Site L) : Op (Site L) :=
  spinX x * spinX y + axisY x * axisY y + (K:ℂ) • (spinZ x * spinZ y)

def matrix (L : ℕ) (g K : ℝ) : Op (Site L) :=
  (∑ a, ∑ x : Site L, interaction K x (x + project L (step a))) +
  (g:ℂ) • ∑ a, ∑ x : Site L, interaction K x (x + project L (diagStep a))

theorem bond (hn : x ≠ y) : interaction K x y = edgeH (-(1/2)) K x y := by
  unfold interaction axisY
  rw [edgeH_eq,Matrix.smul_mul,Matrix.mul_smul,smul_smul,neg_mul_neg,Complex.I_mul_I]
  simp only [Instrument.spinX,Instrument.skewY,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,hop,
    ladder_commute hn false true]
  push_cast
  module

theorem expansion (L : ℕ) (g K : ℝ) :
    matrix L g K = layerH L step (-(1/2)) K +
      (g:ℂ) • layerH L diagStep (-(1/2)) K := by
  simp only [matrix,layerH,bond (neighbor_ne L _ _),bond (diag_distinct _ _)]

theorem hermitian (L : ℕ) (g K : ℝ) : (matrix L g K).IsHermitian := by
  simp only [IsHermitian,expansion,layerH,conjTranspose_add,conjTranspose_smul,
    conjTranspose_sum,(edgeH_hermitian _ _ _ _).eq,Complex.star_def,Complex.conj_ofReal]

theorem energy (g K : ℝ) (ψ : Wave (Site L)) :
    (ev ψ (matrix L g K)).re = torusEnergy (1/2) K g ψ := by
  simp only [expansion,layerH,torusEnergy,exchange_eq,ev_add,ev_smul,ev_sum,
    Complex.add_re,Complex.re_ofReal_mul,Complex.re_sum,edgeH_ev]

end SpinHamiltonian
end FrustratedXXZ
