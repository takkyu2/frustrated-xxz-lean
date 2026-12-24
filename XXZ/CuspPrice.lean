module

public import XXZ.CuspSum

/-!
# Exact longitudinal bond saving on the full sphere in terms of the charge-two matrix element
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset CellOrder Neel Pulse.Axis

variable {t K μ a b p q : ℝ} {L : ℕ} {ω η ξ : State}
  {x y : Cell} {z : ℂ}

theorem neutral (hz : ‖z‖ = 1) (ω : State) (x y : Cell) :
    longitudinalBond (phase z ω) x y = longitudinalBond ω x y := by
  unfold longitudinalBond joint corr
  rw [phase_neutral hz,phase_neutral hz,phase_neutral hz] <;> norm_num [charge]

theorem saving (ht : 0 < t) (he : Top t η) (hs : a^2+b^2=1)
    (hc : Neel.cosine a b=0) (hd : Neel.sine a b=1) (x : Cell) (e : Bool) :
    longitudinalBond (meridian a b η) x (x+step e) = longitudinalBond η x (x+step e) -
      4 * (η [(0,false),(step e,false)]).re := by
  have h := quarter_bond (pure_phase Complex.norm_I (top_point ht he 1)).min.1.1 hs hc hd x e
  have hy : phase Complex.I η [(x,false),(x+step e,false)] =
      -η [(x,false),(x+step e,false)] := by
    simp [phase,XY.rotate,wordPhase]
  have hz : corr (phase Complex.I η) x (x+step e) = corr η x (x+step e) :=
    phase_neutral Complex.norm_I η _ (by norm_num [charge])
  have hx : η [(x,false),(x+step e,false)] = η [(0,false),(step e,false)] := by
    simpa [relabel] using he.1.1.2 x [(0,false),(step e,false)]
  rw [stabilize ht he hs,neutral Complex.norm_I,hz,hy,Complex.neg_re] at h
  rw [quarter_bond he.1.1.1 hs hc hd,← hx]
  linarith only [h]

theorem rate (ht : 0 < t) (he : Top t η) (hs : a^2+b^2=1) (hz : ‖z‖ = 1) (e : Bool) :
    longitudinalBond (cellMean 1 (ray η a b z)) 0 (step e) = longitudinalBond η 0 (step e) -
      4 * Neel.sine a b ^ 2 * (η [(0,false),(step e,false)]).re := by
  obtain ⟨p,q,hp,hc,hd⟩ := choose_angle (c:=0) (d:=1) (by norm_num)
  have hv (x : Cell) : longitudinalBond η x (x+step e) = longitudinalBond η 0 (step e) := by
    have hr (w : Word Cell) := he.1.1.2 x w
    unfold longitudinalBond joint corr
    conv_rhs => rw [← hr _,← hr [(0,true),(0,false)],← hr [(step e,true),(step e,false)]]
    simp [relabel]
  have hl := mean_longitudinal (meridian p q η) e
  simp only [saving ht he hp hc hd,hv,block_const] at hl
  rw [ray,rotation_mean,neutral hz,averaged ht he hs hp hc hd]
  linear_combination (Neel.sine a b ^ 2) * hl

end XY.Square.Cusp
