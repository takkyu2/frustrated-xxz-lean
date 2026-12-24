module

public import XXZ.WallPush

/-!
# Uniform charge gap on every even torus and the infinite-volume plateau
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

theorem center_eigen (hg : Ground t K (2*K+h) L ψ) (hn : HasCount n ψ) :
    center t K L *ᵥ ψ =
      ((energy t K (2*K+h) L ψ + h*n + K * volume L : ℝ):ℂ) • ψ := by
  funext σ
  have he := congrFun hg.eigen σ
  rw [center,add_mulVec,smul_mulVec,one_mulVec,Pi.add_apply]
  simp only [full_eq,sub_mulVec,Pi.sub_apply,mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at he ⊢
  by_cases hs : ψ σ = 0
  · simpa [hs] using he
  rw [hn σ hs] at he ⊢
  push_cast at he ⊢
  linear_combination he

theorem lower_box (hs : Solution boundary (K/2) t v) (hg : Ground t K (2*K+h) L ψ)
    (hn : HasCount n ψ) :
    (level (K/2) v).re + (2*K-128*t)*|(n:ℝ)-volume L/2| ≤
      -boxPressure t K (2*K+h) L * volume L + h*n + K * volume L := by
  have hm := hg.modulus hs.pos
  have he := push_eigen (center_eigen hm hn.modulus)
  have hl := hs.lower (push_nonzero hg.1) (push_above hn.modulus) he
  rw [Complex.ofReal_re] at hl
  rw [hm.pressure,neg_div,neg_neg,div_mul_cancel₀ _ (volume_pos _).ne']
  linarith

theorem vacuum_exact (hs : Solution boundary (K/2) t v) (hL : Even (L+3)) :
    level (K/2) v = (((-boxPressure t K (2*K) L + K) * volume L : ℝ):ℂ) := by
  obtain ⟨ψ,n,hg,hn⟩ := sector_ground t K (2*K+0) L
  have hb := lower_box hs hg hn
  rw [add_zero] at hb
  have he := vacuum_trial hs hL
  have hc : 0 ≤ 2*K-128*t := by linarith [hs.large,hs.pos]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    linarith [he.1,mul_nonneg hc (abs_nonneg ((n:ℝ)-volume L/2))]
  · exact he.2

theorem gap (ht : 0 < t) (hk : 128*t ≤ K) (hL : Even (L+3)) :
    ChargeGap t K L (2*K-128*t) := by
  obtain ⟨v,hs⟩ := exists_solution (regular L) ht (show 64*t ≤ K/2 by linarith)
  apply (gap_iff _ _ _ (by linarith : 0 ≤ 2*K-128*t)).mpr
  intro h hh
  refine le_antisymm ?_ (box_center_lower _ _ _ _)
  obtain ⟨ψ,n,hg,hn⟩ := sector_ground t K (2*K+h) L
  have he := lower_box hs hg hn
  rw [vacuum_exact hs hL,Complex.ofReal_re] at he
  have hb : h * ((n:ℝ)-volume L/2) ≤ (2*K-128*t)*|(n:ℝ)-volume L/2| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hh (abs_nonneg _)))
  apply le_of_mul_le_mul_right _ (volume_pos L)
  linarith

theorem plateau (ht : 0 < t) (hk : 128*t ≤ K) : 2*K-128*t ≤ width t K := by
  refine width_of_gaps (by linarith) (frequently_atTop.mpr ?_)
  intro n
  exact ⟨2*n+1,by omega,gap ht hk ⟨n+2,by omega⟩⟩

end XY.Square.Walls
