module

public import XXZ.TorSelect
public import XXZ.Hard

/-!
# The zone corner selects the larger bond component
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Instrument Pulse.Axis

variable {L : ℕ} {t K r x z d : ℝ} {ω : State} {ψ : Wave (Site L)} {m : ℤ}

theorem corner (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hn : HasCount m ψ) : 0 ≤ (2*t-K)*(Cx (inBox L ψ) - Cz (inBox L ψ)) := by
  have he : 0 ≤ first false t K ψ (color L) := by
    rw [first,osc_shift hg (sample_adj ..),two_mul,Complex.add_re,ev_shifted]
    exact add_nonneg (sub_nonneg.mpr (hg.rayleigh _)) (sub_nonneg.mpr (hg.rayleigh _))
  have hb (i : Site L) (a : Bool) :
      (ev ψ (osc (sample false (color L)) (indexed L (piece t K (2*K)) (i,a)))).re =
        2 * ((2*t-K)*(Cx (inBox L ψ) - Cz (inBox L ψ))) := by
    simp only [indexed,bond_read hl ht hg hn,offset,slope,Bool.false_eq_true,ite_false,
      color_step hl,neg_sq,sq (color L i),mul_neg,color_unit]
    ring
  simp only [first,box_eq,osc,ad_sum,← sum_neg_distrib,ev_sum,Complex.re_sum] at he
  rw [Fintype.sum_prod_type] at he
  unfold osc at hb
  simp only [hb,sum_const,card_univ,nsmul_eq_mul,Fintype.card_bool,Nat.cast_ofNat] at he
  apply nonneg_of_mul_nonneg_right _ (volume_pos L)
  unfold volume
  linarith only [he]

theorem Selected.compare (h : Selected t K ω) (ht : 0 < t) :
    0 ≤ (2*t-K)*(Cx ω - Cz ω) := by
  refine h.closed (P := fun η => 0 ≤ (2*t-K)*(Cx η - Cz η))
    (isClosed_le continuous_const ?_) fun hl hg hn => corner hl ht hg hn
  unfold Cx Cz G checker checkerCorr joint corr
  fun_prop

theorem Selected.edges (h : Selected t K ω) (ht : 0 < t) (a : Bool) :
    (corr ω 0 (step a)).re = 2*Cx ω ∧ checker ω (step a) = Cz ω := by
  constructor
  · refine h.closed (P := fun η => (corr η 0 (step a)).re = 2*Cx η)
      (isClosed_eq ?_ ?_) fun _ hg _ => ?_
    · unfold corr; fun_prop
    · unfold Cx G corr; fun_prop
    rw [Cx,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hg.axis_eq ht a
  refine h.closed (P := fun η => checker η (step a) = Cz η)
    (isClosed_eq ?_ ?_) fun _ hg _ => z_step ht hg a
  · unfold checker checkerCorr joint corr; fun_prop
  · unfold Cz checker checkerCorr joint corr; fun_prop

theorem Selected.energy (h : Selected t K ω) (ht : 0 < t) :
    pressure t K (2*K) = 8*t*Cx ω + 2*K*Cz ω + K/2 := by
  have hw := h.min ht
  have he (a : Bool) : joint ω 0 (step a) = rho ω - 1/4 - Cz ω := by
    rw [← (h.edges ht a).2,checker,checker_formula hw.1,stagger_zero,stagger_step]
    ring
  have hp := hw.pressure
  simp only [densityEnergy,pairs,he,Fintype.sum_bool,(h.edges ht _).1] at hp
  linarith

theorem Selected.trials (h : Selected t K ω) (ht : 0 < t) :
    t ≤ 8*t*Cx ω + 2*K*Cz ω ∧ K/2 ≤ 8*t*Cx ω + 2*K*Cz ω := by
  have hp := pressure_trial t K (2*K) (s:=1/2) (by norm_num)
  have hc := (hard_floor t (2*K)).trans (uncompressed_floor t K (2*K))
  rw [h.energy ht] at hp hc
  constructor <;> linarith

end XY.Square.Momentum
