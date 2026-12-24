module

public import XXZ.Ready

/-!
# Complementing transverse squares by polarization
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

theorem parallelogram (t K μ : ℝ) (ω : State) (A B : Spot) :
    size t K μ ω (A+B) + size t K μ ω (A-B) =
      2 * size t K μ ω A + 2 * size t K μ ω B := by
  simp only [size,dot_plus,dot_sub,dot_add,dot_diff]
  ring

def diff (d : Bool) (x y : Cell) := exciter d x - exciter d y

def pairCost (t K μ : ℝ) (ω : State) (x y : Cell) :=
  size t K μ ω (diff true x y) + size t K μ ω (diff false x y)

structure Complete (t K μ : ℝ) (A : Spot) : Prop where
  driveX : Drive true A
  aligned : ∀ ω, Extremal t K μ ω → transverse ω = 0 → Silent t K μ ω A
  neg : Ready t K μ (fun ω => -size t K μ ω A)

theorem Complete.sub (ha : Complete t K μ A) (hb : Complete t K μ B) :
    Complete t K μ (A-B) := by
  refine ⟨ha.driveX.sub hb.driveX,
    fun ω h hx => (ha.aligned _ h hx).sub (hb.aligned _ h hx),?_⟩
  have hp := Ready.plusX (ha.driveX.add hb.driveX)
    (fun ω h hx => (ha.aligned _ h hx).add (hb.aligned _ h hx))
  apply (hp.add ((ha.neg.add hb.neg).scale (by norm_num : (0:ℝ) ≤ 2))).equal
  intro ω _
  linarith only [parallelogram t K μ ω A B]

theorem NoGrad.complete (hg : NoGrad t K μ) (x : Cell) :
    Complete t K μ (exciter true x) := by
  refine ⟨drive _ _,fun ω h hx => hg.stationary h hx x,?_⟩
  exact (Ready.constant _ _ _ (-1)).equal (fun _ h => by rw [size_exciter h])

theorem NoGrad.pairCost_neg (hg : NoGrad t K μ) (x y : Cell) :
    Ready t K μ (fun ω => -pairCost t K μ ω x y) := by
  have h := ((hg.complete x).sub (hg.complete y)).neg
  have k := Ready.minusY ((drive false x).sub (drive false y)) (fun ω h => hg ω h false x y)
  exact (h.add k).equal fun ω _ => by unfold pairCost diff; ring

theorem NoGrad.reverse (hg : NoGrad t K μ) (x y z : Cell) :
    Ready t K μ (fun ω =>
      pairCost t K μ ω x z - 2 * pairCost t K μ ω x y - 2 * pairCost t K μ ω y z) := by
  have h := (((hg.complete x).sub (hg.complete y)).sub ((hg.complete y).sub (hg.complete z))).neg
  have k := Ready.minusY (((drive false x).sub (drive false y)).sub
      ((drive false y).sub (drive false z)))
    (fun ω h => (hg ω h false x y).sub (hg ω h false y z))
  apply (h.add k).equal
  intro ω _
  have hp (d) := parallelogram t K μ ω (diff d x y) (diff d y z)
  simp only [diff,sub_add_sub_cancel] at hp
  unfold pairCost diff
  linarith only [hp true,hp false]

theorem pairCost_zero (t K μ : ℝ) (ω : State) (x : Cell) :
    pairCost t K μ ω x x = 0 := by simp [pairCost,diff,size,dot]

theorem pairCost_symm (t K μ : ℝ) (ω : State) (x y : Cell) :
    pairCost t K μ ω x y = pairCost t K μ ω y x := by
  simp only [pairCost,diff,size,dot_sub,dot_diff]
  ring

end XY.Square.Pulse
