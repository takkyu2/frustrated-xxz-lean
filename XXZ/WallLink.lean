module

public import XXZ.WallHamiltonian

/-!
# Intertwiner from all wall configurations to all spin configurations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)}

def link (L : ℕ) : Matrix (Config (Site L)) (Index (Edge L)) ℂ :=
  Matrix.of fun σ F => if walls σ = F then 1 else 0

theorem link_apply (y : Coeff (Edge L)) (σ : Config (Site L)) :
    (link L *ᵥ y) σ = y (walls σ) := by simp [link,mulVec_apply,dotProduct]

theorem rotate_link (e : Edge L) (y : Coeff (Edge L)) (σ : Config (Site L)) :
    (rotate e *ᵥ (link L *ᵥ y)) σ = (flip boundary e *ᵥ y) (walls σ) := by
  rw [rotate_mv,link_apply,mulVec_apply,dotProduct]
  by_cases he : e ∈ walls σ
  · simp [he,flip]
  · simp [he,flip,wall_switch he]

theorem intertwine (t K : ℝ) (u : Coeff (Edge L)) :
    center t K L *ᵥ (link L *ᵥ u) = link L *ᵥ (wallH boundary (K/2) t *ᵥ u) := by
  rw [center_eq,wallH]
  funext σ
  simp only [sub_mulVec,smul_mulVec,Matrix.sum_mulVec,Pi.sub_apply,Pi.smul_apply,
    Finset.sum_apply,link_apply,mulVec_diagonal,rotate_link,size,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_natCast,mul_assoc]

theorem link_eq (t K : ℝ) (L : ℕ) :
    center t K L * link L = @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
      (link L) (wallH boundary (K/2) t) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro u
  rw [← mulVec_mulVec,← mulVec_mulVec,intertwine]

theorem reverse_rotate {e : Edge L} (h : e ∉ walls σ ∧ switch e σ = τ) :
    e ∉ walls τ ∧ switch e τ = σ := by
  rw [← h.2]
  constructor
  · simpa [switch,eq_comm] using h.1
  · funext x
    simp [switch]

theorem sym_center (t K : ℝ) (L : ℕ) : (center t K L)ᵀ = center t K L := by
  have he (e : Edge L) : (rotate e)ᵀ = rotate e := by
    ext σ τ
    have hi : (e ∉ walls τ ∧ switch e τ = σ) ↔ (e ∉ walls σ ∧ switch e σ = τ) :=
      ⟨reverse_rotate,reverse_rotate⟩
    simp only [transpose_apply,rotate,of_apply,hi]
  rw [center_eq]
  simp only [transpose_sub,diagonal_transpose,transpose_smul,transpose_sum,he]

theorem reverse_move {e : Edge L} {A B : Index (Edge L)}
    (h : e ∉ A ∧ A ∆ boundary e = B) : e ∉ B ∧ B ∆ boundary e = A := by
  have hb : e ∉ boundary e := fun he => (mem_filter.mp he).2
    ⟨fun _ => Or.inr rfl,fun _ => Or.inl rfl⟩
  rw [← h.2,symmDiff_symmDiff_cancel_right]
  simp [mem_symmDiff,hb,h.1]

theorem sym_wall (t K : ℝ) (L : ℕ) :
    (wallH (boundary (L := L)) K t)ᵀ = wallH boundary K t := by
  have he (e : Edge L) : (flip boundary e)ᵀ = flip boundary e := by
    ext A B
    have hi : (e ∉ B ∧ B ∆ boundary e = A) ↔ (e ∉ A ∧ A ∆ boundary e = B) :=
      ⟨reverse_move,reverse_move⟩
    simp only [transpose_apply,flip,of_apply,hi]
  simp only [wallH,size,transpose_sub,diagonal_transpose,transpose_smul,transpose_sum,he]

end XY.Square.Walls
