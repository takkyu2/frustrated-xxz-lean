module

public import XXZ.StripTurn
public import XXZ.TorSelect

/-!
# A variational comparison of the pressures under exchange of spin axes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Neel

open CellOrder Finset Matrix Pulse.Axis

variable {L : ℕ} {t K a b : ℝ} {ω : State} {x y : Cell}

theorem mean_longitudinal (η : State) (e : Bool) :
    longitudinalBond (cellMean 1 η) 0 (step e) - 1 =
      block 1 (fun i => longitudinalBond η (liftSite 1 i) (liftSite 1 i + step e) - 1) := by
  simp only [longitudinalBond,add_sub_cancel_right,joint,corr,mean_word,atPos,block,Shifts.word,plane,relabel,
    List.map_cons,List.map_nil,add_zero,Complex.re_sum,Complex.smul_re,smul_eq_mul,
    mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem tilted_energy (hw : TI ω) (hz : Symmetric ω)
    (hs : a^2+b^2=1) (hc : cosine a b=0) (hd : sine a b=1) (t K : ℝ) :
    densityEnergy t K (2*K) (cellMean 1 (meridian a b ω)) =
      densityEnergy ((2*t+K)/4) (2*t) (2*(2*t)) ω + (2*t-K)/2 := by
  have hp := mean_ti (meridian_period (L:=1) (by decide) hs
    (show Repeats 1 ω from ⟨hw.1,fun _ => hw.2 _⟩))
  let η := cellMean 1 (meridian a b ω)
  have he (e) : cost η 0 (step e) = cost ω 0 (step e) := by
    simp only [η,mean_cost,meridian_cost hs hw.1]
    rw [← mean_cost,mean_of_ti hw]
  have hl (e) : longitudinalBond η 0 (step e) - 1 =
      -2 * (corr ω 0 (step e)).re - 1 := by
    have hv (x : Cell) : corr ω x (x+step e) = corr ω 0 (step e) := by
      simpa only [corr,Shifts.word,plane,relabel,List.map_cons,List.map_nil,add_zero] using
        (show ω (plane.word x [(0,true),(step e,false)]) = ω _ from hw.2 x _)
    rw [mean_longitudinal]
    simp only [meridian_bond hw.1 hz hs hc hd,hv,block_const]
  have hf (x) : (corr ω x x).re = rho ω := diag_pair hw x
  have hg (x) : (corr η x x).re = rho η := diag_pair hp x
  change densityEnergy t K (2*K) η = _
  simp only [densityEnergy,pairs,Fintype.sum_bool,cost,longitudinalBond,hf,hg] at he hl ⊢
  linear_combination t/2 * he true + t/2 * he false +
    (K-2*t)/4 * hl true + (K-2*t)/4 * hl false

theorem pressure_turn (h : 0 < 2*t+K) :
    pressure ((2*t+K)/4) (2*t) (2*(2*t)) - t ≤ pressure t K (2*K) - K/2 := by
  obtain ⟨ω,hw⟩ := Momentum.select ((2*t+K)/4) (2*t)
  have he := hw.min (by linarith)
  obtain ⟨a,b,hs,hc,hd⟩ := choose_angle (c:=0) (d:=1) (by norm_num)
  have hv := variational_bound t K (2*K)
    (mean_ti (meridian_period (L:=1) (by decide) hs (periodic_of_min he 1).1))
  rw [tilted_energy he.1 hw.symm hs hc hd,he.pressure] at hv
  linarith only [hv]

end XY.Square.Neel
