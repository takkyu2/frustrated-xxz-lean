module

public import XXZ.WallLink

/-!
# Pushing a charged vector to wall space and pulling the vacuum back
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)}

variable {v : Coeff (Edge L)} {n : ℤ}

theorem push_nonzero (hu : mass ψ = 1) : modulus ψ ᵥ* link L ≠ 0 := by
  have hm : ∃ σ, ψ σ ≠ 0 := by
    by_contra! hz
    simp [mass,hz] at hu
  obtain ⟨σ,hσ⟩ := hm
  intro h
  have he := congrArg Complex.re (congrFun h (walls σ))
  simp only [vecMul_apply,dotProduct,col_apply,modulus,link,of_apply,Pi.zero_apply,
    Complex.re_sum,Complex.zero_re,mul_ite,mul_one,mul_zero,apply_ite Complex.re,
    Complex.ofReal_re] at he
  exact (ne_of_gt (sum_pos' (fun i _ => by split <;> simp)
    ⟨σ,mem_univ _,by simp [hσ]⟩)) he

theorem push_above (hn : HasCount n ψ) :
    Above (ψ ᵥ* link L) (4*|(n:ℝ)-volume L/2|) := by
  intro F hF
  by_contra h
  apply hF
  rw [vecMul_apply,dotProduct]
  apply sum_eq_zero
  intro σ _
  by_cases hs : ψ σ = 0
  · simp [hs]
  have ht := charge_le σ
  rw [hn σ hs] at ht
  have hf : walls σ ≠ F := fun hh => h (hh ▸ ht)
  simp [link,hf]

theorem push_eigen {z : ℂ} (he : center t K L *ᵥ ψ = z • ψ) :
    ψ ᵥ* link L ᵥ* wallH boundary (K/2) t = z • (ψ ᵥ* link L) := by
  have hy : ψ ᵥ* center t K L = z • ψ := by
    rw [← mulVec_transpose,sym_center,he]
  rw [vecMul_vecMul,← link_eq,← vecMul_vecMul,hy,smul_vecMul]

theorem vacuum_pulled (hs : Solution boundary (K/2) t v) (hL : Even (L+3)) :
    ∃ φ, 0 < mass φ ∧ center t K L *ᵥ φ = level (K/2) v • φ := by
  let y := (exp (field v)).row ∅
  obtain ⟨σ,hσ⟩ := empty_of_even hL
  have he : (link L *ᵥ y) σ = 1 := by rw [link_apply,hσ]; exact hs.vac.1
  refine ⟨link L *ᵥ y,mass_pos_at (he.trans_ne one_ne_zero),?_⟩
  rw [intertwine,← vecMul_transpose (wallH boundary (K/2) t),sym_wall,show y ᵥ* wallH boundary (K/2) t = _ from hs.vac.2,
    mulVec_smul]

theorem vacuum_trial (hs : Solution boundary (K/2) t v) (hL : Even (L+3)) :
    (-boxPressure t K (2*K) L + K) * volume L ≤ (level (K/2) v).re ∧
    (level (K/2) v).im = 0 := by
  obtain ⟨φ,hφ,hc⟩ := vacuum_pulled hs hL
  have hz : ev φ (center t K L) = level (K/2) v * (mass φ:ℂ) := by
    rw [← ev_one,← ev_smul]
    simp only [ev,hc,smul_mulVec,one_mulVec]
  rw [center,ev_add,ev_smul,ev_one,ev_real (hamiltonian_hermitian ..)] at hz
  obtain ⟨u,hg⟩ := exists_ground t K (2*K) L
  have hb := hg.rayleigh φ
  have he := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,zero_mul,mul_zero,add_zero,sub_zero,zero_add] at he hi
  refine ⟨?_,(mul_eq_zero.mp hi.symm).resolve_right hφ.ne'⟩
  rw [add_mul,hg.pressure,neg_div,neg_neg,div_mul_cancel₀ _ (volume_pos _).ne']
  apply le_of_mul_le_mul_right _ hφ
  unfold energy at hb ⊢
  linarith

end XY.Square.Walls
