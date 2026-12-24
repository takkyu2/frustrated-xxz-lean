module

public import XXZ.Installed

/-!
# Collective insertions as a condensate window up to a single-site error
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {t K μ : ℝ} {p : ℕ → Box t K μ} {m : ∀ i, Table (Site (p i).L)}

variable {κ : Type} [Fintype κ] {η : State} {C z r : ℝ}
open Real


variable {X : Type} [Fintype X] {u : Wave X}

theorem mass_collective (u : Wave X) (x : κ → X) (b : Bool) :
    mass (collective x b *ᵥ u) =
    ∑ i, ∑ j, (br (ladder (x i) b *ᵥ u) (ladder (x j) b *ᵥ u)).re := by
  have he := congrArg Complex.re (br_self (collective x b *ᵥ u))
  rw [sum_comm]
  simpa only [collective,Matrix.sum_mulVec,sum_br,br_sum,Complex.re_sum,Complex.ofReal_re] using he.symm

theorem one_more (hu : mass u = 1) {x y : X} (b : Bool) :
    (br (ladder x b *ᵥ u) (ladder y b *ᵥ u)).re ≤
      (br (ladder x false *ᵥ u) (ladder y false *ᵥ u)).re + if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl,br_self,br_self,Complex.ofReal_re,Complex.ofReal_re]
    exact ((ladder_contracts _ _ _).trans_eq hu).trans (le_add_of_nonneg_left (mass_nonneg _))
  rw [ite_eq_right h,add_zero]
  cases b
  · exact le_rfl
  rw [br_re_flip,br_mul,br_mul,ladder_adj,ladder_adj,Bool.not_false,Bool.not_true,
    ladder_commute (Ne.symm h)]

theorem Box.collective_le (q : Box t K μ) (f : κ ↪ Cell) [Nonempty κ]
    (hf : Function.Injective (project q.L ∘ f)) (b : Bool) :
    mass (collective (project q.L ∘ f) b *ᵥ q.v) ≤
      (Fintype.card κ : ℝ)^2 * (window q.state (univ.map f) + 1 / (Fintype.card κ : ℝ)) := by
  rw [mass_collective]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    one_more q.unit (x := (project q.L ∘ f) i) (y := (project q.L ∘ f) j) b))).trans ?_
  have hh (i j) : (br (ladder ((project q.L ∘ f) i) false *ᵥ q.v)
      (ladder ((project q.L ∘ f) j) false *ᵥ q.v)).re = pair q.state (f i) (f j) := by
    rw [br_mul,ladder_adj,Bool.not_false,← hop,← hop_word]
    rfl
  simp only [hh,hf.eq_iff,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    nsmul_eq_mul,mul_one,window_mapped]
  have hp : (0:ℝ) < Fintype.card κ := by positivity
  apply le_of_eq
  field_simp

def grasp (q : Box t K μ) (f : κ ↪ Cell) (b : Bool)
    (u : κ → Wave (Site q.L)) (j : κ) :=
  (br (u j) (ladder (project q.L (f j)) b *ᵥ q.v)).re

theorem Box.trace_ineq (q : Box t K μ) (f : κ ↪ Cell) [Nonempty κ]
    (hf : Function.Injective (project q.L ∘ f)) (b : Bool)
    (u : κ → Wave (Site q.L)) (hc : 0 < C) (hu : ∀ j, mass (u j) ≤ C) :
    |part κ C * ∑ j, grasp q f b u j| ≤
      √(√((Fintype.card κ : ℝ)^2 * (window q.state (univ.map f) + 1 / (Fintype.card κ : ℝ)))) +
      √(∑ σ, faults (family (installed q (part κ C) u)) (project q.L ∘ f) b σ) := by
  let e : κ ↪ Option κ := ⟨some,fun _ _ => Option.some.inj⟩
  have he := diagonal_bound q.modulus_eq q.unit
    (installed_unit u (part_ok hc hu)) e (project q.L ∘ f) b
  simp only [show ∀ i, e i = some i from fun _ => rfl,installed,smul_br,Complex.conj_ofReal,
    Complex.re_ofReal_mul,← mul_sum] at he
  exact he.trans (add_le_add_left (sqrt_le_sqrt (sqrt_le_sqrt (q.collective_le f hf b))) _)


end XY.Square.Selection
