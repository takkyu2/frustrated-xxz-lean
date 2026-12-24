module

public import XXZ.ChartTest

/-!
# A time-dependent linear drive with a static second order magnetic source
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


structure Waveform (X : Type) where
  G : Op X
  A : ℂ → Op X
  B : ℂ → Op X
  U : ℂ → Op X
  V : ℂ → Op X

namespace Waveform

variable {X : Type} [Fintype X] {w : Waveform X}

def atTime (w : Waveform X) (z r : ℂ) : Frame X :=
  ⟨w.G,w.A r,w.B z,w.U r,deriv w.U r,w.V r,deriv w.V r⟩

def rotate (w : Waveform X) (s : ℝ) (r : ℂ) := s • w.U r + s^2 • w.V r

def drive (w : Waveform X) (s : ℝ) (z r : ℂ) := (w.atTime z r).driven s

def normal (w : Waveform X) (s : ℝ) (z : ℂ) :=
  generator (w.rotate s) (w.drive s z)

structure Smooth (w : Waveform X) : Prop where
  A : Differentiable ℂ w.A
  B : Differentiable ℂ w.B
  U : Differentiable ℂ w.U
  V : Differentiable ℂ w.V
  valid : ∀ z, ∀ t : ℝ, (w.atTime z t).Valid
  fixed : ∀ z, ∀ t : ℝ, herm (w.atTime z t).col = herm (w.atTime z 0).col

namespace Smooth

variable (h : w.Smooth)
include h

theorem rot (s : ℝ) : Differentiable ℂ (w.rotate s) :=
  (h.U.const_smul s).add (h.V.const_smul (s^2))

theorem flow (s : ℝ) (z : ℂ) : Differentiable ℂ (w.drive s z) :=
  (differentiable_const w.G |>.add (h.A.const_smul s)).add (differentiable_const (s^2 • w.B z))

theorem cont (s : ℝ) : Continuous (Function.uncurry (w.drive s)) :=
  (continuous_const (y := w.G) |>.add ((continuous_const (y := s)).smul
    (h.A.continuous.comp continuous_snd))).add
      ((continuous_const (y := s^2)).smul (h.B.continuous.comp continuous_fst))

theorem form (s : ℝ) (z r : ℂ) : w.normal s z r = (w.atTime z r).matrix s := by
  rw [normal,generator_eq (h.rot s),show deriv (w.rotate s) r =
    s • deriv w.U r + s^2 • deriv w.V r from
      (((h.U r).hasDerivAt.const_smul s).add ((h.V r).hasDerivAt.const_smul (s^2))).deriv]
  rfl

theorem tail (s : ℝ) (z : ℂ) : Differentiable ℂ (fun r => (w.atTime z r).tail s) := by
  have hm := generator_diff (h.rot s) (h.flow s z)
  simp only [Frame.tail,← h.form]
  apply (show Differentiable ℂ (w.normal s z) from hm).sub
  have hu := h.U
  have hv := h.V
  have hh := h.A
  have hu' := hu.deriv
  have hv' := hv.deriv
  simp only [atTime,Frame.row,Frame.col,leading,nextTerm,adOp]
  fun_prop

theorem main (s : ℝ) (z : ℂ) (t : ℝ) :
    rate (w.normal s z) t = (w.atTime z 0).target s + herm ((w.atTime z t).tail s) := by
  rw [rate,h.form,Frame.main_part _ (h.valid _ _),Frame.target,h.fixed]
  rfl

end Smooth
end Waveform

end XY.Square.Pulse
