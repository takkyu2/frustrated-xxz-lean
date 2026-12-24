module

public import J1J2.SharpTop

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Sharp

open XY XY.Square XY.Square.Instrument XY.Square.Switch Neel Finset Matrix

variable {ω η : State}

variable {X : Type} [Fintype X] {f : X ↪ Cell} {i j : X} {a : Bool}

theorem skew (h : TI η) (f : X ↪ Cell) (i j : X) :
    readout (XY.phase Complex.I η) f (Instrument.skewY i * Instrument.skewY j) = -transverseKernel η (f j - f i) := by
  let w := XY.phase Complex.I η
  have hw : TI w := h.stationary.rotate (q:=fun _ => Complex.I)
    (fun _ => Complex.norm_I) (by intros; rfl)
  have he (u v : Bool) : moment (pull f w) (ladder i u * ladder j v) =
      w [(0,u),(f j - f i,v)] := by
    have hh := (hw.1.valid.rep f).word [(i,u),(j,v)]
    simp only [wordOp_cons,wordOp_nil,mul_one,pull_apply,relabel_cons,relabel_nil] at hh
    rw [hh]
    simpa only [relabel_cons,relabel_nil,add_zero,add_sub_cancel] using
      hw.2 (f i) [(0,u),(f j - f i,v)]
  change readout w _ _ = _
  simp only [readout,Instrument.skewY,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
    moment_sub,moment_smul,Complex.sub_re,Complex.re_ofReal_mul,he]
  simp [w,XY.phase,XY.rotate,wordPhase,transverseKernel]
  ring

theorem vertical (h : Top (1/2) η) (hp : f j = f i + step a) :
    readout (XY.phase Complex.I η) f (spinZ i * spinZ j) =
      ((η [(0,false),(step a,false)]).re - XY.pair η 0 (step a))/2 := by
  rw [readout,spinZ_pair (minimizer h).1,← z_formula h a,hp,
    joint_shift (minimizer h).1]
  simp only [joint,rho]
  rw [phase_neutral Complex.norm_I _ _ (by norm_num [XY.charge]),
    phase_neutral Complex.norm_I _ _ (by norm_num [XY.charge])]

theorem oscillator (h : Top (1/2) η) (hp : f j = f i + step a) (u : X → ℝ) :
    readout (XY.phase Complex.I η) f (osc (mode spinX u) (piece (1/2) 1 (2*1) i j)) =
      XY.pair η 0 (step a) * (u i + u j)^2 := by
  have hn : i ≠ j := by
    rintro rfl
    exact step_ne a (left_eq_add.mp hp).symm
  have hs := skew h.1.1 f i j
  rw [hp,add_sub_cancel_left,transverse h.1.1 _ (step_ne a).symm] at hs
  have hv := vertical h hp
  rw [osc_x _ _ _ hn]
  simp only [readout,moment_add,moment_smul,Complex.add_re,Complex.re_ofReal_mul] at hv hs ⊢
  rw [hv,hs]
  ring

end FrustratedXXZ.Sharp
