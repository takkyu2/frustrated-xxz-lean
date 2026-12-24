module

public import XXZ.PathStatic

/-!
# Reversing the hopping sign along arbitrary lattice paths
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r M R ε : ℝ}

variable {d : Bool}

variable {C : Spot}


variable {V U : State → ℝ}

def LinkTest (t K μ : ℝ) (x y : Cell) := Testable t K μ (fun ω => pairCost t K μ ω x y)

variable {x y z : Cell}

theorem LinkTest.symm (h : LinkTest t K μ x y) : LinkTest t K μ y x :=
  Testable.equal h fun _ _ => pairCost_symm ..

theorem LinkTest.trans (h : LinkTest t K μ x y) (k : LinkTest t K μ y z) (hg : NoGrad t K μ) :
    LinkTest t K μ x z := by
  have he := (Testable.add h k).scale (by norm_num : (0:ℝ) ≤ 2)
  exact (he.add (.of_ready (hg.reverse x y z))).equal fun _ _ => by ring

theorem NoGrad.neighbor (hg : NoGrad t K μ) (x : Cell) (a : Bool) : LinkTest t K μ x (x+step a) := by
  have hn : x ≠ x+step a := fun he => step_ne a (by symm; simpa using he)
  have hc := Testable.of_ready (hg.pairCost_neg 0 (step (!a)))
  have hu := Testable.of_ready (Ready.constant t K μ 8)
  apply (((Testable.hopping t K μ).add hc).add hu).equal
  intro ω h
  rw [pairCost_eq h (step_ne _),pairCost_eq h hn,pair_shift h.1,coherence,Fintype.sum_bool]
  cases a <;> simp only [Bool.not_true,Bool.not_false] <;> ring

theorem NoGrad.wired (hg : NoGrad t K μ) (x y : Cell) : LinkTest t K μ x y := by
  let f := LinkTest t K μ x
  have he (a i) : f (i+step a) = f i := by
    apply propext
    exact ⟨fun h => LinkTest.trans h (hg.neighbor i a).symm hg,
      fun h => LinkTest.trans h (hg.neighbor i a) hg⟩
  change f y
  rw [constant_of_steps f he y,← constant_of_steps f he x]
  exact Testable.equal (.of_ready (Ready.constant _ _ _ 0)) fun _ _ => (pairCost_zero ..).symm

theorem NoGrad.negative (hg : NoGrad t K μ) (x y : Cell) :
    Testable t K μ (fun ω => -(corr ω x y).re) := by
  by_cases he : x = y
  · subst y
    exact (Testable.density _ _ _).equal fun _ h => by rw [← diag_pair h.1 x]; rfl
  have hu := Testable.of_ready (Ready.constant t K μ (-4))
  apply ((Testable.add (hg.wired x y) hu).scale (by norm_num : (0:ℝ) ≤ 1/8)).equal
  intro ω h
  rw [pairCost_eq h he]
  change _ = - pair ω x y
  ring

theorem NoGrad.test_window (hg : NoGrad t K μ) (F : Finset Cell) :
    Testable t K μ (fun ω => -window ω F) := by
  have ht := Testable.sum (F := fun x ω => ∑ y ∈ F, -(corr ω x y).re) F
    (fun x _ => Testable.sum (F := fun y ω => -(corr ω x y).re) F (fun y _ => hg.negative x y))
  apply (ht.scale (by positivity : (0:ℝ) ≤ ((F.card : ℝ)^2)⁻¹)).equal
  intro ω _
  simp only [window,sum_neg_distrib,div_eq_inv_mul,mul_neg]

end XY.Square.Pulse
