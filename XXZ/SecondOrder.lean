module

public import XXZ.Soft

/-!
# A second-order normal form with an extensive third-order error
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X} {a b : ℝ} {d e : ℕ}


def moving (Q Q' D : Op X) := D + turn Q (Q' + adOp Q D) Q

def leading (G A U U' : Op X) := A + (U' + adOp U G)

def nextTerm (G A B U U' V V' : Op X) :=
  B + (V' + adOp V G + adOp U A) + (1/2:ℝ) • adOp U (U' + adOp U G)

variable {ι : Type} {v : Scale ι} {A B : v.Family} {n m : ℕ}


theorem Tight.congr (h : Tight v n A) (he : ∀ i, A i = B i) : Tight v n B :=
  funext he ▸ h

theorem Soft.congr (h : Soft v n A) (he : ∀ i, A i = B i) : Soft v n B :=
  funext he ▸ h

theorem expansion {G U U' V V' : v.Family}
    (hg : Tight v 0 G) (ha : Tight v 1 A) (hb : Tight v 2 B)
    (hu : Tight v 1 U) (hu' : Tight v 1 U') (hv : Tight v 2 V) (hv' : Tight v 2 V') :
    Soft v 3 (fun i => moving (U i + V i) (U' i + V' i) (G i + A i + B i) -
      (G i + leading (G i) (A i) (U i) (U' i) +
        nextTerm (G i) (A i) (B i) (U i) (U' i) (V i) (V' i))) := by
  let Q : v.Family := fun i => U i + V i
  let Z : v.Family := fun i => U' i + V' i + adOp (Q i) (G i + A i + B i)
  let R : v.Family := fun i => U' i + adOp (U i) (G i)
  let T : v.Family := fun i => V' i + adOp (V i) (G i) + adOp (U i) (A i)
  have hq : Tight v 1 Q := hu.add (hv.relax (by decide))
  have hz : Tight v 1 Z := (hu'.add (hv'.relax (by decide))).add
    (hq.ad ((hg.add (ha.relax (by decide))).add (hb.relax (by decide))))
  have ht : Tight v 2 T := (hv'.add (hv.ad hg)).add (hu.ad ha)
  have h₃ : Tight v 3 (fun i => Z i - R i - T i) := by
    refine ((hv.ad ha).add (hq.ad hb)).congr fun i => ?_
    unfold Z R T Q adOp
    noncomm_ring
  have h₂ : Tight v 2 (fun i => Z i - R i) :=
    ((h₃.relax (by decide : 2 ≤ 3)).add ht).congr fun i => sub_add_cancel _ _
  have h₄ : Tight v 3 (fun i => adOp (Q i) (Z i) - adOp (U i) (R i)) := by
    refine ((hv.ad hz).add (hu.ad h₂)).congr fun i => ?_
    unfold Q adOp
    noncomm_ring
  refine (((hq.turn hz).add h₃.soften).add (h₄.soften.real (1/2))).congr fun i => ?_
  simp only [moving,leading,nextTerm,Z,Q,R,T,smul_sub]
  abel

end XY.Square.Pulse
