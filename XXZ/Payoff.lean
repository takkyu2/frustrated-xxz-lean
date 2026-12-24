module

public import XXZ.SpectralRead

/-!
# Finite odd moments determine each polynomial lower approximant to the response
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


def massTerm (s : Lines) (p : Coeff) :=
  ∑ k ∈ p.support, ∑ j ∈ p.support, p k * p j * s.moment (2*(k+j)+1)

theorem gain_sum (s : Lines) (p : Coeff) : gain s p =
    ∑ i, s.weight i * s.gap i * poly p (s.gap i) := by
  simp only [gain,Lines.moment,poly,Finsupp.sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ]
  ring

theorem drag_sum (s : Lines) (p : Coeff) : drag s p =
    ∑ i, s.weight i * s.gap i * (s.gap i)^2 * poly p (s.gap i)^2 := by
  simp only [drag,Lines.moment,poly,Finsupp.sum,sq,Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [pow_add,pow_one]
  ring

theorem mass_sum (s : Lines) (p : Coeff) : massTerm s p =
    ∑ i, s.weight i * s.gap i * poly p (s.gap i)^2 := by
  simp only [massTerm,Lines.moment,poly,Finsupp.sum,sq,Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [mul_add,pow_add,pow_succ]
  ring

theorem reward_eq (s : Lines) (ν : ℝ) (p : Coeff) :
    reward s ν p = 2*gain s p - drag s p - ν^2*massTerm s p := by
  rw [gain_sum,drag_sum,mass_sum,reward,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {t K ν : ℝ} {ω : State}
theorem penalty_nn (s : Lines) (p : Coeff) : 0 ≤ massTerm s p := by
  rw [mass_sum]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (s.weight_nn _) (s.gap_nn i)) (sq_nonneg _)

theorem penalty_limit {b : ℕ → ProbeBox t K (2*K)} (hb : Matches b ω) (p : Coeff) :
    ∃ x : ℝ, 0 ≤ x ∧ Tendsto (fun n => massTerm ((b n).lines false) p) atTop (𝓝 x) := by
  let q := fun n => Expansion.probe (Expansion.field t K (2*K) 0) (Expansion.flux t false) n ω
  let x := ∑ k ∈ p.support, ∑ j ∈ p.support, p k * p j * q (2*(k+j)+1)
  have he : Tendsto (fun n => massTerm ((b n).lines false) p) atTop (𝓝 x) :=
    tendsto_finsetSum p.support fun k _ => tendsto_finsetSum p.support fun j _ =>
      (hb.moment false (show Odd (2*(k+j)+1) from ⟨_,rfl⟩)).const_mul (p k*p j)
  exact ⟨x,ge_of_tendsto he (Eventually.of_forall fun _ => penalty_nn _ _),he⟩

end XY.Square.Dynamic
