module

public import J1J2.Thermodynamic

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix
open scoped ComplexOrder


variable {L : ℕ} {t K g : ℝ} {X : Type} [Fintype X]
  {ψ φ : Wave (Site L)}

theorem z_swap (x y : X) : spinZ x * spinZ y = spinZ y * spinZ x := by
  simp only [spinZ,Matrix.sub_mul,Matrix.mul_sub,smul_mul,Matrix.mul_smul,mul_one,one_mul]
  rw [occupation_commute]
  module

theorem edgeH_swap (t K : ℝ) (x y : X) : edgeH t K x y = edgeH t K y x := by
  rw [edgeH_eq,edgeH_eq,z_swap,add_comm (hop x y)]

theorem edgeH_hermitian (t K : ℝ) (x y : X) : (edgeH t K x y).IsHermitian := by
  simp only [IsHermitian,edgeH_eq,conjTranspose_add,conjTranspose_smul,hop_adj,
    star_neg,Complex.star_def,Complex.conj_ofReal,conjTranspose_mul,spin_adjoint]
  rw [z_swap,add_comm (hop y x)]

theorem residual_pos (L : ℕ) (t K g : ℝ) : (residual t K g L).PosSemidef := by
  apply ev_real_le_posSemidef _ (residual_lower _ _ _ _)
  simp only [IsHermitian,residual,boxH,layerH,conjTranspose_sub,conjTranspose_add,
    conjTranspose_smul,conjTranspose_sum,conjTranspose_one,(edgeH_hermitian _ _ _ _).eq,
    Complex.star_def,Complex.conj_ofReal]

theorem BoxGround.iff_kernel (hm : mass ψ = 1) :
    BoxGround t K g ψ ↔ residual t K g L *ᵥ ψ = 0 := by
  rw [← quadratic_kernel (residual_pos _ _ _ _),residual,ev_sub,ev_smul,ev_one,hm,
    Complex.ofReal_one,mul_one,Complex.sub_re,Complex.ofReal_re,boxH_ev,sub_eq_zero]
  refine ⟨fun h => ?_,fun h => ⟨hm,fun φ hφ => h.le.trans (box_lower hφ t K g)⟩⟩
  rw [h.value,div_mul_cancel₀ _ (volume_pos L).ne']

theorem BoxGround.eigen (h : BoxGround t K g ψ) :
    boxH L t K g *ᵥ ψ = ((boxMin t K g L * volume L : ℝ) : ℂ) • ψ := by
  have hz := (BoxGround.iff_kernel h.1).mp h
  rwa [residual,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at hz

theorem BoxGround.first (hψ : BoxGround t K g ψ) (h : Even (L+3))
    (ht : 0 ≤ t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g ≤ 1/2) (a : Bool) (u : Site L) :
    BoxGround t K g ((line h a u).first ψ) := by
  have hs : 0 ≤ 1-2*g := by linarith
  let d := line h a u
  have h1 := (d.first_mass ψ).trans hψ.1
  have h2 := (d.second_mass ψ).trans hψ.1
  have hA := (change_total (by simp : (1:ℂ) * conj 1 = 1) h
    (mul_nonneg hs ht) (mul_nonneg hs hk) a u ψ hψ.1).2
  have hB := mul_le_mul_of_nonneg_left (coupled_decreases h a u ht hk ψ) hg
  have hv : finiteEnergy t K g (d.first ψ) + finiteEnergy t K g (d.second ψ) ≤
      2 * finiteEnergy t K g ψ := by
    rw [← split_energy,← split_energy t K g (d.second ψ),← split_energy t K g ψ]
    unfold change at hB
    unfold d
    linarith only [hA,hB]
  refine ⟨h1,fun φ hφ => le_trans ?_ (hψ.2 φ hφ)⟩
  change finiteEnergy _ _ _ (d.first ψ) ≤ _
  linarith only [hv,hψ.2 _ h2]

theorem normalize_wave (ψ : Wave X) (hn : ψ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ mass (c • ψ) = 1 := by
  have hm : mass ψ ≠ 0 := by
    intro he
    apply hn
    funext σ
    simpa using (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
      (fun x _ => sq_nonneg ‖ψ x‖)).mp he σ (Finset.mem_univ _)
  have hs := (mass_nonneg ψ).lt_of_ne hm.symm
  refine ⟨((Real.sqrt (mass ψ))⁻¹ : ℝ),by positivity,?_⟩
  rw [mass_smul]
  simp [abs_of_nonneg,Real.sqrt_nonneg,inv_pow,Real.sq_sqrt hs.le,hm]

end FrustratedXXZ
