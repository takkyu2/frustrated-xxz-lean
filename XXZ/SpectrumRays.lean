module

public import XXZ.SpectrumCenter

/-!
# Four incident rays and their joint spin algebra
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

abbrev Ray := Bool × Bool
def ray (e : Ray) := if e.2 then step e.1 else -step e.1
def starAt (i : Site L) (e : Ray) := i + project L (ray e)
def arms (R : Site L → Op (Site L)) (i : Site L) := ∑ e, R (starAt i e)

theorem neg_proj (L : ℕ) (x : Cell) : project L (-x) = -project L x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← project_add,neg_add_cancel,project_zero]

theorem separate : ∀ᶠ L in atTop, ∀ i : Site L, Function.Injective (starAt i) := by
  have hf : Function.Injective ray := by
    have h : ∀ e f : Ray, ray e = ray f → e = f := by decide +kernel
    exact fun _ _ => h _ _
  filter_upwards [project_eventually_injective ⟨ray,hf⟩] with L hl i e f he
  exact hl (add_left_cancel he : project L (ray e) = _)

theorem away (i : Site L) (e : Ray) : i ≠ starAt i e := by
  rcases e with ⟨a,b⟩
  cases b
  · change i ≠ i + project L (-step a)
    rw [neg_proj,← sub_eq_add_neg]
    exact fun hh => neighbor_ne L (i - project L (step a)) a (by rw [sub_add_cancel]; exact hh.symm)
  exact neighbor_ne L i a

theorem arm_adj {P : Site L → Op (Site L)} (h : ∀ i, (P i)ᴴ = P i) (i : Site L) :
    (arms P i)ᴴ = arms P i := by simp only [arms,conjTranspose_sum,h]

theorem arm_skew (i : Site L) : (arms Instrument.skewY i)ᴴ = -arms Instrument.skewY i := by
  simp only [arms,conjTranspose_sum,skew_adjoint,sum_neg_distrib]

theorem arm_comm {P Q : Site L → Op (Site L)} (i : Site L)
    (h : ∀ j, i ≠ j → adOp (P i) (Q j) = 0) : Commute (P i) (arms Q i) := by
  apply sub_eq_zero.mp
  rw [← adOp,arms,ad_sum]
  exact sum_eq_zero fun e _ => h _ (away i e)

theorem arm_ad {P Q R : Site L → Op (Site L)} {i : Site L}
    (hi : Function.Injective (starAt i))
    (h : ∀ j k, adOp (P j) (Q k) = if j=k then R k else 0) :
    adOp (arms P i) (arms Q i) = arms R i := by
  rw [arms,arms,ad_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [ad_swap,ad_sum]
  simp only [fun k => ad_swap (Q (starAt i e)) (P (starAt i k)),h,hi.eq_iff,
    ← sum_neg_distrib,neg_neg,sum_ite_eq',mem_univ,ite_true]

theorem as_arms (q : Bool) (i : Site L) (t K : ℝ) :
    along q t K i true + along q t K i false =
      ∑ e, force q t K i (starAt i e) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,along,starAt,ray,ite_true,
    Bool.false_eq_true,ite_false,neg_proj,sub_eq_add_neg]

end XY.Square.Momentum.Spectrum
