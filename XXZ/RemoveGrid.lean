module

public import XXZ.TileTest

/-!
# Removing the readout while the test square is held fixed
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}

variable {a : Series t K μ η} {F : ℕ → Spot}
variable {ι : Type} [Fintype ι] {u : κ → Waves a} {r : ℝ}

open Coins
variable {D : ℝ}
variable {s : Scale κ C}

variable {L : ℕ} {g : Site L → Waves a} {l : Scale (Site L) C}
variable {h E : ℝ} {x : Cell} {b : Bool}

theorem Regular.tiled (hs : Regular a u s) (hu : Bundle a u C) (L : ℕ) :
    Tendsto (fun p => total t K μ L (tiled s u L p))
      iter (𝓝 (total t K μ L (fun w => η (relabel (liftSite L) w)))) := by
  let f := liftSite L
  unfold total XY.total countPairs
  refine Tendsto.add (tendsto_finsetSum _ (fun i _ => ?_)) (Tendsto.const_mul _
    (tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun b _ => ?_))))
  · exact ((tendsto_finsetSum _ fun b _ =>
      hs.pair hu (f i) (f (i + project L (step b)))).const_mul _).sub
        ((hs.pair hu (f i) (f i)).const_mul _)
  · exact hu.joint s (f i) (f (i + project L (step b)))

theorem Regular.mean (hs : Regular a u s) (hu : Bundle a u C) (L : ℕ) :
    Tendsto (fun p => ∑ i, (moment (family (tests s u p)) (pauliX (tile a L p i))).re)
      iter (𝓝 (volume L * transverse η)) := by
  simpa only [sum_const,card_univ,nsmul_eq_mul,volume,tile,Function.comp_apply] using
    tendsto_finsetSum univ fun i _ => hs.x hu (liftSite L i)

def basePt (L : ℕ) (x : Cell) (j : Site L) := liftSite L j - x

theorem Regular.delta (hs : Regular a g l) (hg : Bundle a g C) (r : ℝ) (j : Site L)
    (hj : Shadow a (Pulse.diff true x (x+step b)) (basePt L x j) C (g j)) :
    Tendsto (fun p => contrast l g b r p j) iter
      (𝓝 (if seam L j b then 0 else r * residue t K μ (Pulse.diff true x (x+step b)) η)) := by
  by_cases he : seam L j b
  · simp [he,contrast,placed]
  rw [ite_eq_right he]
  have hr := (hs.read hg hj).const_mul r
  refine hr.congr (fun p => ?_)
  rw [show basePt L x j + (x+step b) = liftSite L (j + project L (step b)) by
      rw [off_seam j b he,basePt,← add_assoc,sub_add_cancel],
    show basePt L x j + x = liftSite L j by rw [basePt,sub_add_cancel]]
  simp only [contrast,placed,ite_eq_right he,tile,Function.comp_apply,strength,
    mul_sub,Finset.mul_sum,sum_sub_distrib,mul_assoc]

theorem Regular.deltas (hs : Regular a g l) (hg : Bundle a g C) (r : ℝ)
    (hj : ∀ j, Shadow a (Pulse.diff true x (x+step b)) (basePt L x j) C (g j)) :
    Tendsto (fun p => ∑ j, contrast l g b r p j) iter
      (𝓝 ((volume L-(L+3:ℝ))* (r * residue t K μ (Pulse.diff true x (x+step b)) η))) := by
  have he (d : ℝ) : (∑ j, if seam L j b then (0:ℝ) else d) = (volume L-(L+3:ℝ))*d := by
    have ht (j) : (if seam L j b then (0:ℝ) else d) = d - if seam L j b then d else 0 := by
      split <;> simp
    simp only [ht,sum_sub_distrib,seam_sum,sum_const,card_univ,nsmul_eq_mul,volume,sub_mul]
  rw [← he]
  exact tendsto_finsetSum _ fun j _ => hs.delta hg r _ (hj _)

theorem Floor.limit (hf : Floor t K μ h E L) (hh : 0 < h)
    (hs : Regular a g l) (r : ℝ)
    (hj : ∀ j, Shadow a (Pulse.diff true x (x+step b)) (basePt L x j) C (g j)) :
    E + h*(volume L * transverse η) + h*((volume L-(L+3:ℝ))*
      (r * residue t K μ (Pulse.diff true x (x+step b)) η)) ≤
    total t K μ L (fun w => η (relabel (liftSite L) w)) + 32*h*(volume L * (r^2*(8*C))) := by
  have hg := shadows hj
  exact le_of_tendsto_of_tendsto
    (((hs.mean hg L).const_mul h).const_add E |>.add ((hs.deltas hg r hj).const_mul h))
    ((hs.tiled hg L).add_const _) (hf.trial hh hg l b r)


end XY.Square.Selection
