module

public import XXZ.TorSpin

/-!
# Pointwise infrared tests for the longitudinal and transverse Bragg masses
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Instrument Pulse.Axis

variable {L : ℕ} {t K r x z d : ℝ} {ω : State} {ψ : Wave (Site L)} {m : ℤ}

theorem transverse_eq_half (hw : TI ω) (hs : Symmetric ω) (hr : rho ω = 1/2) (x : Cell) :
    transverseKernel ω x = oneBody ω x / 2 := by
  have he : (ω [(0,false),(x,true)]).re = (ω [(0,true),(x,false)]).re := by
    change pair (holes ω) 0 x = pair ω 0 x
    by_cases hz : 0 = x
    · subst x
      change rho (holes ω) = rho ω
      rw [rho_holes hw.1,hr]
      norm_num
    exact local_holes_pair hw.1 hz
  rw [transverseKernel,hs _ (by norm_num [XY.charge]),hs [(0,false),(x,false)]
    (by norm_num [XY.charge])]
  simp only [oneBody,corr,Complex.add_re,Complex.zero_re,he]
  ring

theorem x_weight (hw : TI ω) (hs : Symmetric ω) (hr : rho ω = 1/2) :
    Gram.weight (transverseKernel ω) = condensate ω / 2 := by
  have hl := (kernel_pos false hw).limit (by
    intro x
    change |transverseKernel ω x| ≤ 1
    rw [transverse_eq_half hw hs hr,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith [oneBody_bound hw.1 x])
  have he (L : ℕ) : XY.sample L (transverseKernel ω) = window ω (square L) / 2 := by
    rw [Gram.sample_window,← square_eq,← square_window hw]
    simp only [Gram.square,Gram.cross,transverse_eq_half hw hs hr,← sum_div]
    ring
  exact tendsto_nhds_unique hl (((condensate_limit hw).div_const 2).congr'
    (Eventually.of_forall fun i => (he i).symm))

theorem Selected.axis_test (h : Selected t K ω) (ht : 0 < t) (hk : 0 < K) (hr : 0 < r)
    (ha : 4*t*Cx ω/K ≤ x) (hx : 0 ≤ x) :
    Cz ω - ((r^2+x)*0.489+x*0.373)/(4*r) ≤ bz ω := by
  have hb := h.bounds ht hk.le true hk
  have he : near (kernel true ω) = Cz ω := by
    simp only [near,kernel,ite_true,(h.edges ht _).2,add_self_div_two]
  rw [← checker_weight (h.min ht).1,← he]
  exact hb.infrared hr ha ha hx hx

theorem Selected.plane_test (h : Selected t K ω) (ht : 0 < t) (hk : 0 ≤ K) (hr : 0 < r)
    (ha : (2*t*Cx ω + K*Cz ω)/(2*t) ≤ x) (hb : (K*Cx ω + 2*t*Cz ω)/(2*t) ≤ z)
    (hx : 0 ≤ x) (hz : 0 ≤ z) :
    Cx ω - ((r^2+x)*0.489+z*0.373)/(4*r) ≤ condensate ω / 2 := by
  have hp := h.bounds ht hk false (show 0 < 2*t by positivity)
  have hw := h.min ht
  have hh := half_rho ht hk hw
  have he : near (kernel false ω) = Cx ω := by
    simp only [near,kernel,Bool.false_eq_true,ite_false,transverse_eq_half hw.1 h.symm hh,
      oneBody,(h.edges ht _).1]
    ring
  rw [← x_weight hw.1 h.symm hh,← he]
  exact hp.infrared hr ha hb hx hz

end XY.Square.Momentum
