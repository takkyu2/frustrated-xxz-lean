module

public import XXZ.MoveSource

/-!
# Local energy control of transposition gains for arbitrary low-lying ensembles
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {L : ℕ} {m n : Table (Site L)} {ω η : State}
  {t K μ h E δ : ℝ} {S : Finset (Word Cell)} {ψ : Wave (Site L)}

variable {p : Box t K μ} {q : Config X → ℝ}

def Box.H (p : Box t K μ) := changed t K μ p.h p.L p.F

def debt (p : Box t K μ) (m : Table (Site p.L)) :=
  total t K μ p.L m - p.h * (2*bias p.L m) + Diag.mean m p.F

theorem debt_pure (p : Box t K μ) (ψ : Wave (Site p.L)) :
    debt p (pureMoments ψ) = (ev ψ p.H).re := by
  have hr : Rep (pureMoments ψ) := by
    simpa [family] using (rep_family (fun _ : Unit => ψ))
  rw [debt,total_pure,bias_pure,Diag.mean_op hr,moment_pure,Box.H,changed,fieldOp,ev_add,ev_sub,
    ev_smul,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul]
  rfl

theorem debt_add (p : Box t K μ) (m n : Table (Site p.L)) :
    debt p (m+n) = debt p m + debt p n := by
  simp only [debt,total,XY.total,countPairs,joint,pair,Diag.mean,Diag.prob,Diag.entry,bias,
    Pi.add_apply,Complex.add_re,add_mul,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← mul_sum]
  ring

theorem debt_zero (p : Box t K μ) : debt p 0 = 0 := by
  simpa using (debt_add p 0 0).symm

theorem debt_family {ι : Type} [Fintype ι] (p : Box t K μ) (v : ι → Wave (Site p.L)) :
    debt p (family v) = ∑ i, (ev (v i) p.H).re := by
  unfold family
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp [debt_zero]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,debt_add,ih,debt_pure]

theorem Box.nonneg (p : Box t K μ) (u : Wave (Site p.L)) : 0 ≤ (ev u p.H).re := by
  have he : (0:ℂ) ≤ ev u p.H := p.pos.dotProduct_mulVec_nonneg u
  exact (Complex.nonneg_iff.mp he).1

theorem debt_nn {m : Table (Site p.L)} (hm : Rep m) : 0 ≤ debt p m := by
  obtain ⟨v,rfl⟩ := hm
  rw [debt_family]
  exact sum_nonneg fun _ _ => p.nonneg _

variable {m : Table (Site p.L)}

theorem charge_blend (hm : m ∈ ensembles (Site p.L)) (hδ : δ ∈ Set.Icc (0:ℝ) 1)
    (f : Bool ↪ Site p.L) :
    total t K μ p.L m - total t K μ p.L (root (Switch.blend δ (Diag.prob m) f))
    ≤ debt p m + 2*p.ε*δ := by
  have hp := debt_nn (p := p)
    (ensemble_family (root_mem ((Switch.prob_law hm).blend hδ f)))
  have hb := bias_blend hm hδ f
  have he := blend_price p.small hm hδ f
  unfold debt at *
  linarith only [hp,mul_le_mul_of_nonneg_left hb p.field.le,he]

end XY.Square.Selection
