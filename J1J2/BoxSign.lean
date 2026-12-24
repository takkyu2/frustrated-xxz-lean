module

public import J1J2.SurfaceTriplet
public import J1J2.Stability

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset TorusWindow

namespace FiniteOrder

variable {L : ℕ} {t K g : ℝ} {ω : State} {ψ : Wave (Site L)}

theorem third (he : Even (L+3)) (hg : 0 ≤ g) (hu : g < 1/2)
    (h : TorusGround (1/2) 1 g ψ) :
    zRate g (averaged L ψ) = physical (1/2) 1 g (averaged L ψ) / 3 := by
  rw [FiniteSweep.level_rate he hg hu h,FiniteSweep.level,← h.average he]

/-- Variational comparison against the isotropic ground vector in the same finite torus,
avoiding any division of a surface error by the distance to η = 1. -/
theorem sign (he : Even (L+3)) (hg : 0 ≤ g) (hu : g < 1/2)
    (hk : 0 ≤ K) (h : TorusGround (1/2) K g ψ) :
    (K ≤ 1 → 0 ≤ dev g (inBox L ψ)) ∧ (1 ≤ K → dev g (inBox L ψ) ≤ 0) := by
  rw [← h.average_eq he (by norm_num) hk hg hu]
  unfold dev
  rcases eq_or_ne K 1 with rfl|hne
  · rw [third he hg hu h]
    constructor <;> intro <;> linarith
  obtain ⟨ξ,hξ⟩ := FiniteSweep.exists_ground he g 1
  have hl := FiniteSweep.minimum h hξ.1
  rw [physical_affine _ _ 1 K,physical_affine _ _ 1 K (averaged L ξ),third he hg hu hξ] at hl
  have hcomp := mul_nonneg (add_nonneg hk two_pos.le)
    (sub_nonneg.mpr (FiniteSweep.minimum hξ h.1))
  have hv : (K-1)*(3*zRate g (averaged L ψ) - physical (1/2) 1 g (averaged L ψ)) ≤ 0 := by
    linarith only [hl,hcomp]
  constructor
  · intro a
    exact nonneg_of_mul_nonpos_right hv (sub_neg.mpr (a.lt_of_ne hne))
  intro a
  exact nonpos_of_mul_nonpos_right hv (sub_pos.mpr (a.lt_of_ne hne.symm))

/-- All three squared staggered moments agree exactly at η=1. -/
theorem xz (he : Even (L+3)) (hg : 0 ≤ g) (hu : g < 1/2)
    (h : TorusGround (1/2) 1 g ψ) : magnet false ψ = magnet true ψ := by
  have hx (i : Site L) : Neel.horizontal i = (2:ℂ) • spinX i := by
    simp only [Neel.horizontal,spinX,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,two_smul]
    module
  have hp (i j : Site L) : ev ψ (spinZ i * spinZ j) = ev ψ (spinX i * spinX j) := by
    have hh := FiniteSweep.fixed_x he hg hu h i j
    rw [FiniteSweep.vertical_pair,hx,hx,Matrix.smul_mul,Matrix.mul_smul,ev_smul,ev_smul] at hh
    linear_combination hh / 4
  have hs (a : Bool) : (∑ i : Site L, staggerSpin a i)ᴴ = ∑ i : Site L, staggerSpin a i := by
    simp [conjTranspose_sum,stagger_adj]
  unfold magnet
  congr 1
  apply Complex.ofReal_injective
  rw [← ev_square,← ev_square,hs,hs]
  simp only [sum_mul,mul_sum,ev_sum,staggerSpin,ite_true,Bool.false_eq_true,ite_false,
    Matrix.smul_mul,Matrix.mul_smul,ev_smul,hp]

theorem rescale (hk : 0 < K) (h : TorusGround (1/2) K g ψ) :
    TorusGround ((1/2)/K) 1 g ψ := by
  have hs (v : State) : K * physical ((1/2)/K) 1 g v = physical (1/2) K g v := by
    rw [physical_split,physical_split (1/2) K]
    field_simp
  refine ⟨h.1,fun φ hv => ?_⟩
  apply (div_le_div_iff_of_pos_right (volume_pos L)).mp
  rw [← average_physical h.1,← average_physical hv]
  apply le_of_mul_le_mul_left _ hk
  rw [hs,hs]
  exact FiniteSweep.minimum h hv

end FiniteOrder
end FrustratedXXZ
