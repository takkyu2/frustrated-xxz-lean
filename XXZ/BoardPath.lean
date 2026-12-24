module

public import XXZ.BoardSilent

/-!
# Recovering both signs of the static correlation by the parallelogram law
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}


def cost (t K : ℝ) (x y : Cell) (ω : State) :=
  size t K (2*K) ω (chess x - chess y)

theorem cost_eq (h : Minimizes t K (2*K) ω) (x y : Cell) :
    cost t K x y ω = 1/2 - 2 * checkerCorr ω x y := by
  rw [cost,size,dot_sub,dot_diff,dot_diff,dot_sym h (chess_patch y) (chess_patch x)]
  simp only [chess_dot h,checker_formula h.1,stagger_unit,joint_diag h.1]
  ring

theorem cost_neighbor (h : Minimizes t K (2*K) ω) (x : Cell) (a : Bool) :
    cost t K x (x+step a) ω = 1 + 2 * joint ω 0 (step a) - 2*rho ω := by
  rw [cost_eq h,checker_formula h.1,stagger_add,stagger_step,← mul_assoc (stagger x),
    stagger_unit,joint_shift h.1]
  ring

def Link (t K : ℝ) (x y : Cell) := Test t K (cost t K x y)

variable {z : Cell}

theorem Link.symm (h : Link t K x y) : Link t K y x := by
  apply Test.congr h
  intro ω _
  simp only [cost,size,dot_sub,dot_diff]
  ring

theorem Link.trans (ht : 0 ≤ t) (hk : 0 < K) (h : Link t K x y) (k : Link t K y z) :
    Link t K x z := by
  have he := (Test.add h k).scale (by norm_num : (0:ℝ) ≤ 2)
  have hu := ((difference ht hk x y).sub (difference ht hk y z)).neg
  apply (he.add hu).congr
  intro ω _
  have hp := parallelogram t K (2*K) ω (chess x - chess y) (chess y - chess z)
  rw [sub_add_sub_cancel] at hp
  unfold cost
  linarith only [hp]

theorem step_link (ht : 0 ≤ t) (hk : 0 < K) (x : Cell) (a : Bool) : Link t K x (x+step a) := by
  have hn : Test t K (fun ω => -cost t K 0 (0+step (!a)) ω) :=
    (difference ht hk ..).neg
  apply (((Test.static t K (-2)).add (Test.const t K 2)).add hn).congr
  intro ω h
  rw [cost_neighbor h,cost_neighbor h,densityEnergy,pairs,Fintype.sum_bool,Fintype.sum_bool]
  cases a <;> simp only [Bool.not_true,Bool.not_false] <;> ring

theorem link (ht : 0 ≤ t) (hk : 0 < K) (x y : Cell) : Link t K x y := by
  let f := Link t K x
  have he (a i) : f (i+step a) = f i := by
    apply propext
    exact ⟨fun h => Link.trans ht hk h (step_link ht hk i a).symm,
      fun h => Link.trans ht hk h (step_link ht hk i a)⟩
  change f y
  rw [constant_of_steps f he y,← constant_of_steps f he x]
  exact (Test.const t K 0).congr fun _ _ => by simp [cost,size,dot]

theorem pair_test (ht : 0 ≤ t) (hk : 0 < K) (x y : Cell) :
    Test t K (fun ω => -checkerCorr ω x y) := by
  apply ((Test.add (link ht hk x y) (Test.const t K (-1/2))).scale
    (by norm_num : (0:ℝ) ≤ 1/2)).congr
  intro ω h
  rw [cost_eq h]
  ring

end Axis

end XY.Square.Pulse
