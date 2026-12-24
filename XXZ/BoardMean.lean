module

public import XXZ.BoardField

/-!
# Resolving the two characters of the checkerboard quotient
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


theorem color_add (hl : Even (L+3)) (i j : Site L) :
    color L (i+j) = color L i * color L j := by
  simpa only [lifted,color] using color_project hl i (liftSite L j)

theorem block_translate {E : Type} [AddCommGroup E] [Module ℝ E]
    (f : Site L → E) (j : Site L) :
    block L (fun i => f (i+j)) = block L f :=
  Equiv.sum_comp (Equiv.addRight j) (fun i => (volume L)⁻¹ • f i)

theorem color_zero (hl : Even (L+3)) : block L (color L) = 0 := by
  have h := block_translate (color L) (project L (step true))
  simp only [color_step hl,block,smul_neg,sum_neg_distrib] at h
  unfold block
  exact eq_zero_of_neg_eq h

theorem color_abs (i : Site L) : |color L i| = 1 := by
  have he := color_unit i
  exact abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mpr (eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [pow_two,he,one_pow]))

def picked (m : Table (Site L)) :=
  block L fun i => (1 + color L i) • XY.pull (Equiv.addLeft i).toEmbedding m

theorem picked_mem (hl : Even (L+3)) (hm : m ∈ ensembles (Site L)) :
    picked m ∈ ensembles (Site L) := by
  have hs : ∑ i, (volume L)⁻¹ * (1 + color L i) = 1 := by
    simp only [mul_add,mul_one,sum_add_distrib,sum_weight]
    simpa [block] using color_zero hl
  simp only [picked,block,smul_smul]
  exact convex_closedConvexHull.sum_mem
    (fun i _ => mul_nonneg (inv_nonneg.mpr (volume_pos L).le)
      (by linarith [(abs_le.mp (color_abs i).le).1])) hs (fun i _ => pull_ensemble hm _)

def contrast (m : Table (Site L)) (u : Word Cell) :=
  block L fun i => color L i • m (relabel (shiftMap L i) u)

theorem picked_word (hl : Even (L+3)) (m : Table (Site L)) (u : Word Cell) (x : Cell) :
    view (picked m) (plane.word x u) =
      view (central m) u + stagger x • contrast m u := by
  have he (i : Site L) :
      ⇑(Equiv.addLeft i).toEmbedding ∘ project L ∘ (x + ·) = shiftMap L (i+project L x) := by
    funext y
    simp [shiftMap,project_add,add_assoc]
  have hu : view (picked m) (plane.word x u) = block L (fun i =>
      (1+color L i) • m (relabel (shiftMap L (i+project L x)) u)) := by
    simp only [view,picked,block_apply,Pi.smul_apply,pull_apply,Shifts.word,
      plane,relabel_comp,he]
  have hv : view (central m) u = block L (fun i => m (relabel (shiftMap L i) u)) := by
    simp only [view,central,block_apply,pull_apply,relabel_comp]
    rfl
  rw [hu,hv,contrast,← block_translate (fun i => m (relabel (shiftMap L i) u)) (project L x),
    ← block_translate (fun i => color L i • m (relabel (shiftMap L i) u)) (project L x)]
  simp only [block,smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [color_project hl,smul_comm (stagger x) ((volume L)⁻¹),smul_smul (stagger x),
    mul_left_comm,stagger_unit,mul_one,add_smul,one_smul,smul_add]

end Axis

end XY.Square.Pulse
