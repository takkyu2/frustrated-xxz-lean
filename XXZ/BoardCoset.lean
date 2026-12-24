module

public import XXZ.BoardRange

/-!
# Periodic input states on even tori with a prescribed staggered moment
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

open XY.Square.Dynamic Switch
variable {m : Table (Site L)} {u : Word Cell} {μ : ℝ}


variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem exchange (L N : ℕ) (f : Site L → Site N → E) :
    block L (fun i => block N (f i)) = block N (fun j => block L (fun i => f i j)) := by
  simp only [block,smul_sum]
  rw [sum_comm]
  simp only [smul_comm (volume L)⁻¹ (volume N)⁻¹]

theorem distribute_block (a : ℝ) (L : ℕ) (f : Site L → E) :
    a • block L f = block L (fun i => a • f i) := by
  simp only [block,smul_sum,smul_comm a (volume L)⁻¹]

theorem color_flip (hl : Even (L+3)) (j : Site L) (x : Cell) :
    color L (j+project L x) * stagger x = color L j := by
  rw [color_project hl,mul_assoc,stagger_unit,mul_one]

theorem signed_shift (h : Repeats 1 ω) (u : Word Cell) (x : Cell) :
    block 1 (fun j => color 1 j • atPos ω u (liftSite 1 j + x)) =
      stagger x • signedWord ω u := by
  rw [signedWord,distribute_block,← block_translate
    (fun j => stagger x • color 1 j • atPos ω u (liftSite 1 j)) (project 1 x)]
  apply congrArg (block 1)
  funext j
  have he : project 1 (liftSite 1 j + x) = project 1 (liftSite 1 (j+project 1 x)) :=
    by rw [project_add,lifted,lifted]
  rw [period h u he,smul_smul,mul_comm,color_flip four]

def input (ω : State) (L : ℕ) (j : Site 1) :=
  XY.pull (Equiv.addLeft (project L (liftSite 1 j))).toEmbedding
    (XY.pull (liftSite L) (slide plane ω (liftSite 1 j)))

def prepare (ω : State) (L : ℕ) := block 1 (input ω L)

theorem prepare_mem (h : Local ω) (L : ℕ) : prepare ω L ∈ ensembles (Site L) := by
  refine block_mem convex_closedConvexHull _ _ fun j => pull_ensemble ?_ _
  exact (h.valid.restrict ⟨_,plane.inj (liftSite 1 j)⟩) _ _

theorem center_input (ω : State) (L : ℕ) (j : Site 1) (v : Word (Site L)) :
    central (input ω L j) v = sampleBox (slide plane ω (liftSite 1 j)) L v := by
  rw [central,block_apply,sampleBox,block_apply]
  refine Fintype.sum_equiv (Equiv.addRight (project L (liftSite 1 j))) _ _ (fun i => ?_)
  simp only [input,pull_apply,relabel_comp]
  congr 3
  funext z
  simp [add_left_comm,add_assoc]

theorem center_prepare (ω : State) (L : ℕ) :
    central (prepare ω L) = sampleBox (cellMean 1 ω) L := by
  funext v
  have he : central (prepare ω L) v = block 1 (fun j => central (input ω L j) v) := by
    simp only [central,prepare,block_apply,pull_apply]
    exact exchange L 1 (fun i j => input ω L j (relabel (Equiv.addLeft i).toEmbedding v))
  simp only [he,center_input,sampleBox,block_apply,pull_apply,slide,mean_word,atPos]
  exact exchange 1 L _

end Axis

end XY.Square.Pulse
