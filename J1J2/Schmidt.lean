module

public import J1J2.Column

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix
open scoped ComplexOrder

variable {X I : Type} [Fintype X] [Fintype I] {t K g : ℝ}
  {d : Cut X I} {ψ : Wave X} {v : Wave I}

theorem spins_generate {R : Subalgebra ℂ (Op X)} (h : ∀ x, Knows R x) (A : Op X) : A ∈ R := by
  have hw (w : Word X) : wordOp w ∈ R := by
    induction w with
    | nil => rw [wordOp_nil]; exact R.one_mem
    | cons a w ih => rw [wordOp_cons]; exact R.mul_mem (h _ _) ih
  rw [matrix_expansion A]
  exact R.sum_mem (fun _ _ => R.sum_mem (fun _ _ => R.smul_mem (hw _) _))

theorem schmidt_unit (hm : mass ψ = 1) (h : ∀ x, Knows (stableHalf d ψ) x) :
    IsUnit (d.pack ψ) := by
  let A : Op X := Matrix.of fun i j => d.unpack 1 i * conj (ψ j)
  have hp : A *ᵥ ψ = d.unpack 1 := by
    have h1 := ev_one ψ
    rw [hm,Complex.ofReal_one,ev,one_mulVec] at h1
    funext i
    change ∑ j, d.unpack 1 i * conj (ψ j) * ψ j = _
    simp only [mul_assoc,← Finset.mul_sum,h1,mul_one]
  have he : ∀ φ, WithinHalf d ψ φ → WithinHalf d ψ (A *ᵥ φ) := spins_generate h A
  have hz := he ψ (fun _ => id)
  rw [hp] at hz
  apply mulVec_injective_iff_isUnit.mp
  intro v w hv
  have hh := hz (v-w) (by rw [mulVec_sub,hv,sub_self])
  rwa [Cut.pack_unpack,one_mulVec,sub_eq_zero] at hh

variable {L : ℕ} {φ ξ : Wave (Site L)}

/-- Every normalized ground state has full Schmidt rank across the axis cut.
No choice of real coefficients and no sign assertion for the state is needed. -/
theorem BoxGround.full_rank (hφ : BoxGround t K g φ) (he : Even (L+3))
    (ht : 0 < t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) :
    IsUnit ((line he false 0).pack φ) := by
  let d := line he false 0
  have hm := hφ.first he ht.le hk hg hu.le false 0
  have hp : (d.pack (d.first φ)).PosSemidef := by rw [Cut.pack_first]; exact left_pos _
  have hs := schmidt_unit hm.1 (full_control hp hm ht hk hg hu)
  rw [Cut.pack_first] at hs
  have hprod : IsUnit (d.pack φ * (d.pack φ)ᴴ) := by rw [← left_sq]; exact hs.mul hs
  rw [Matrix.isUnit_iff_isUnit_det,det_mul] at hprod
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hprod)

theorem common_column (A B : Op I) (hb : IsUnit B) :
    ∃ (c : ℂ) (v : Wave I), v ≠ 0 ∧ A *ᵥ v = c • (B *ᵥ v) := by
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (B⁻¹*A))
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  have he : (B⁻¹*A) *ᵥ v = c • v := hv.apply_eq_smul
  refine ⟨c,v,hv.2,?_⟩
  have hh := congrArg (B *ᵥ ·) he
  rwa [mulVec_smul,mulVec_mulVec,← Matrix.mul_assoc,
    mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hb),one_mul] at hh

/-- Two independent ground states would produce a nonzero ground state with a
singular coefficient matrix. -/
theorem BoxGround.unique (hφ : BoxGround t K g φ) (hξ : BoxGround t K g ξ)
    (he : Even (L+3)) (ht : 0 < t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ξ := by
  let d := line he false 0
  obtain ⟨c,v,hv,ha⟩ := common_column (d.pack φ) (d.pack ξ) (hξ.full_rank he ht hk hg hu)
  have hz : φ - c • ξ = 0 := by
    by_contra hn
    obtain ⟨z,_,hm⟩ := normalize_wave _ hn
    have hmin : BoxGround t K g (z • (φ - c • ξ)) := by
      rw [BoxGround.iff_kernel hm,mulVec_smul,mulVec_sub,mulVec_smul,
        (BoxGround.iff_kernel hφ.1).mp hφ,(BoxGround.iff_kernel hξ.1).mp hξ,
        smul_zero,sub_zero,smul_zero]
    have hi := mulVec_injective_of_isUnit (hmin.full_rank he ht hk hg hu)
    apply hv
    apply hi
    change (z • (d.pack φ - c • d.pack ξ)) *ᵥ v = (z • (d.pack φ - c • d.pack ξ)) *ᵥ 0
    rw [mulVec_zero,smul_mulVec,sub_mulVec,smul_mulVec,ha,sub_self,smul_zero]
  have hh := sub_eq_zero.mp hz
  refine ⟨c,?_,hh⟩
  have h' := hφ.1
  rw [hh,mass_smul,hξ.1,mul_one] at h'
  nlinarith only [h',norm_nonneg c]

end FrustratedXXZ
