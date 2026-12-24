module

public import XXZ.DoubleWindow

/-!
# Identifying the cofinite limit of a positive kernel from first differences
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Gram

variable {k : Cell → ℝ} {D : ℝ} {F : Finset Cell} {z : Cell}

def Flat (k : Cell → ℝ) : Prop :=
  ∀ y, Tendsto (fun x => k (x+y) - k x) cofinite (𝓝 0)

theorem Flat.smear (h : Flat k) (hF : F.Nonempty) :
    Tendsto (fun x => shifted k F x - k x) cofinite (𝓝 0) := by
  have H : Tendsto (fun x => ∑ i : F, ∑ j : F, (k (x + (j.val - i.val)) - k x))
      cofinite (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (s := (Finset.univ : Finset F)) (fun i _ =>
        tendsto_finsetSum (s := (Finset.univ : Finset F)) (fun j _ => h (j.val - i.val)))
  have hp : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  have hh := H.div_const ((F.card:ℝ)^2)
  rw [zero_div] at hh
  refine hh.congr' (Eventually.of_forall fun x => ?_)
  simp only [shifted,cross,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,nsmul_eq_mul,← add_sub_assoc]
  change (_ - _) / _ = (∑ i : F, ∑ j : F, k (x + j.val - i.val))/(F.card:ℝ)^2 - _
  field_simp

theorem Flat.limit (h : Flat k) (hg : IsKernel k) :
    Tendsto k cofinite (𝓝 (Gram.weight k)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hn : {a | ∃ F : Finset Cell, F.Nonempty ∧ a = Gram.square k F}.Nonempty :=
    ⟨_,{0},Finset.singleton_nonempty _,rfl⟩
  obtain ⟨w,⟨F,hF,rfl⟩,hw⟩ := exists_lt_of_csInf_lt hn
    (show Gram.weight k < Gram.weight k + ε/2 by linarith)
  filter_upwards [far F,Metric.tendsto_nhds.mp (h.smear hF) (ε/2) (by linarith)] with x hx he
  have hn : (doubleSet hx).Nonempty := by
    rw [← Finset.card_pos,double_card]
    exact Nat.mul_pos (by decide) (Finset.card_pos.mpr hF)
  have hl := hg.weight_le _ hn
  rw [double_square hg hx] at hl
  have hu := shifted_le hg F x
  rw [Real.dist_eq,sub_zero,abs_lt] at he
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem Bound.limit (h : Bound k D) (hg : IsKernel k) :
    Tendsto k cofinite (𝓝 (Gram.weight k)) :=
  Flat.limit h.slide hg

variable {ω : State} {t K : ℝ}

theorem checker_limit (ht : 0 ≤ t) (hk : 0 < K) (hm : Minimizes t K (2*K) ω) :
    Tendsto (checkerCorr ω 0) cofinite (𝓝 (bz ω)) := by
  rw [← checker_weight hm.1]
  exact Bound.limit (bound true ht hk.le hm hk) (checker_kernel hm.1)

end XY.Square.Instrument
