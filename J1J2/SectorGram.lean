module

public import J1J2.Twelve
public import XXZ.Sheet.Gram.FastProof

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Sector

open Diag

variable {n : ℕ} {X : Type} [Fintype X] {m : Table X}

/-- Entrywise upper bound holds for the residual of a certified rational Gram decomposition. -/
theorem absolute (h : Rep m) (σ τ : Config X) :
    2*|(Diag.entry m σ τ).re| ≤ prob m σ + prob m τ := by
  obtain ⟨ψ,rfl⟩ := h
  rw [entry_family,Complex.re_sum,prob_family,prob_family,← sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he := Complex.abs_re_le_norm (conj (ψ i σ) * ψ i τ)
  rw [norm_mul,RCLike.norm_conj] at he
  linarith only [he,sq_nonneg (‖ψ i σ‖ - ‖ψ i τ‖)]

def corr (m : Table X) (σ τ : Config X) : ℝ := (Diag.entry m σ τ).re

theorem corr_nonneg (h : Rep m) (v : Config X → ℝ) :
    0 ≤ ∑ σ, ∑ τ, v σ * corr m σ τ * v τ := by
  obtain ⟨ψ,rfl⟩ := h
  simp only [corr,entry_family,Complex.re_sum,mul_sum,sum_mul]
  simp_rw [sum_comm (s:=univ) (t:=univ) (f:=fun (τ i : Config X) =>
    v _ * (conj (ψ i _) * ψ i τ).re * v τ)]
  rw [sum_comm]
  apply sum_nonneg
  intro i _
  let a := fun σ => v σ * (ψ i σ).re
  let b := fun σ => v σ * (ψ i σ).im
  apply (add_nonneg (sq_nonneg (∑ σ, a σ)) (sq_nonneg (∑ σ, b σ))).trans_eq
  simp only [sq,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro τ _
  simp only [a,b,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def within (m : Table X) (c : Config X → ℕ) : Matrix (Config X) (Config X) ℝ :=
  Matrix.of fun σ τ => if c σ = c τ then corr m σ τ else 0

/-- No symmetry assumption on the density matrix is needed. -/
theorem within_nonneg (h : Rep m) (c : Config X → ℕ) (v : Config X → ℝ) :
    0 ≤ ∑ σ, ∑ τ, v σ * within m c σ τ * v τ := by
  have ht (k) := corr_nonneg h (fun σ => if c σ = k then v σ else 0)
  apply (sum_nonneg (s:=univ.image c) fun k _ => ht k).trans_eq
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [sum_comm]
  apply sum_congr rfl
  intro τ _
  rw [sum_eq_single_of_mem (c σ) (mem_image_of_mem c (mem_univ σ))]
  · simp only [within,Matrix.of_apply,ite_true]
    by_cases he : c σ = c τ
    · simp [he]
    simp [he,Ne.symm he]
  intro k _ hk
  simp [Ne.symm hk]

open SquareBand

theorem gram_nonneg (h : Rep m) {F : Gram.Format} {d : ℕ} (hf : F.ready d)
    (c v : Config X → ℕ) :
    0 ≤ ∑ σ, ∑ τ, F.gram d v σ τ * within m c σ τ := by
  rw [Gram.Format.gram_eq hf]
  have hb := hf
  simp only [Gram.Format.ready,Bool.and_eq_true,decide_eq_true_eq] at hb
  apply Gram.pairing hb.1.2
  intro j
  exact within_nonneg h c _

end Sector
end FrustratedXXZ
