module

public import XXZ.TorDual
public import XXZ.Axes

/-!
# Site and Fourier normalizations of both spin correlations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

open Matrix Instrument Pulse.Axis

variable {L : ℕ} {p : Site L} {t K r s d A B : ℝ} {ψ : Wave (Site L)} {q : Bool}
  {u v : Site L → ℝ}

variable {m : ℤ} {ω : State}

theorem two_letters (hi : UniformWave ψ) (i : Site L) (x : Cell) (a b : Bool) :
    ev ψ (ladder i a * ladder (i+project L x) b) =
      inBox L ψ [(0,a),(x,b)] := by
  simpa [pureMoments,inBox] using hi.word i [(0,a),(project L x,b)]

theorem z_read (hi : UniformWave ψ) (hm : mass ψ = 1) (i : Site L) (x : Cell) :
    (ev ψ (spinZ i * spinZ (i+project L x))).re =
      joint (inBox L ψ) 0 x - rho (inBox L ψ) + 1/4 := by
  have he : joint (pureMoments ψ) i (i+project L x) = joint (inBox L ψ) 0 x := by
    simpa only [joint,inBox,relabel_cons,relabel_nil,add_zero,project_zero]
      using congrArg Complex.re (hi.word i
        [(0,true),(0,false),(project L x,true),(project L x,false)])
  rw [Mirror.pair_eq hm,he,hi.pair_self,hi.pair_self]
  ring

theorem diag (hi : UniformWave ψ) (x : Cell) :
    (corr (inBox L ψ) x x).re = rho (inBox L ψ) :=
  hi.pair_self (project L x)

theorem read_axis (hl : Even (L+3)) (hi : UniformWave ψ) (hm : mass ψ = 1)
    (q : Bool) (i : Site L) (x : Cell) :
    (ev ψ (axis q i * axis q (i + project L x))).re = kernel q (inBox L ψ) x := by
  cases q
  · simp only [axis,kernel,Bool.false_eq_true,ite_false,spinX,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_add,Matrix.add_mul,ev_smul,ev_add,Complex.add_re,Complex.re_ofReal_mul,
      transverseKernel,two_letters hi]
    ring
  · simp only [axis,kernel,ite_true,Matrix.smul_mul,Matrix.mul_smul,ev_smul,Complex.re_ofReal_mul,
      z_read hi hm,color_project hl,checker,checkerCorr,stagger_zero,diag hi]
    linear_combination stagger x * (joint (inBox L ψ) 0 x - rho (inBox L ψ) + 1/4) * color_unit i

theorem words (hl : Even (L+3)) (hi : UniformWave ψ) (hm : mass ψ = 1)
    (q : Bool) (x : Cell) :
    ∑ p, (tone p (project L x)).re * structureFactor q ψ p =
      volume L * kernel q (inBox L ψ) x := by
  rw [inverse]
  simp only [read_axis hl hi hm,sum_const,card_univ,nsmul_eq_mul,volume]

def Cx (ω : State) := G ω / 2
def Cz (ω : State) := checker ω (step false)

theorem z_step (ht : 0 < t) (hg : Ground t K (2*K) L ψ) (a : Bool) :
    checker (inBox L ψ) (step a) = Cz (inBox L ψ) := by
  have hi := hg.invariant ht
  cases a
  · rfl
  have he := move_moment (exchangeAxes L) ψ
    [(0,true),(0,false),(project L (step false),true),(project L (step false),false)]
  rw [hg.axes ht] at he
  simp only [relabel_cons,relabel_nil,exchange_step,Bool.not_false,
    show exchangeAxes L 0 = 0 from rfl] at he
  simp only [Cz,checker,checkerCorr,stagger_zero,stagger_step,diag hi]
  simp only [joint,inBox,relabel_cons,relabel_nil,project_zero,he]

end Momentum

end XY.Square
