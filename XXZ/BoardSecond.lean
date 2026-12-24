module

public import XXZ.BoardWindow

/-!
# The second moment in the checkerboard character of an extremal cell state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}


def occAt (ω : State) (x : Cell) := (atPos ω num x).re

theorem occ_real (h : Local ω) (x : Cell) : atPos ω num x = (occAt ω x : ℂ) := by
  change corr ω (x+0) (x+0) = ((corr ω (x+0) (x+0)).re : ℂ)
  exact real_n h _

theorem joint_limit (ht : 0 < t) (hk : 0 < K) (h : Minimizes t K (2*K) ω) (y : Cell) :
    Tendsto (fun z : Cell => joint ω 0 ((1+3) • z + y)) cofinite
      (𝓝 (1/4 + stagger y * bz ω)) := by
  have hh := (Instrument.checker_limit ht.le hk h).comp ((stride 1).free y).tendsto_cofinite
  apply ((hh.const_mul (stagger y)).const_add (1/4)).congr
  intro z
  change 1/4 + stagger y * checkerCorr ω 0 ((1+3) • z + y) = _
  rw [checker_formula h.1,Instrument.half_rho ht hk.le h,stagger_zero,
    stagger_add,even_sign four,one_mul,one_mul,← mul_assoc,stagger_unit]
  ring

theorem second_moment (ht : 0 < t) (hk : 0 < K) (h : Pure t K (2*K) 1 ω) (y : Cell) :
    block 1 (fun i => occAt ω (liftSite 1 i) * occAt ω (liftSite 1 i+y)) =
      1/4 + stagger y * bz (cellMean 1 ω) := by
  have h₀ := h.min.1.1
  have hh := h.second_limit num 0 y
  have hu := Complex.continuous_re.continuousAt.tendsto.comp hh
  have hv := Complex.continuous_re.continuousAt.tendsto.comp
    (sample_converges (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (joint_limit ht hk h.min.2 y)))
  simp only [Function.comp_def,sample_re,Complex.ofReal_re] at hu hv
  have he : (second 1 ω num 0 y).re = 1/4 + stagger y * bz (cellMean 1 ω) := by
    apply tendsto_nhds_unique_of_eventuallyEq hu hv
    refine Eventually.of_forall fun N => ?_
    apply congrArg (XY.sample (E := ℝ) N)
    funext z
    simp only [num,Shifts.word,stride,plane,relabel_cons,relabel_nil,
      add_zero,adjW,flipW,List.reverse_cons,List.reverse_nil,List.map_cons,
      List.map_nil,List.cons_append,List.nil_append,Bool.not_true,Bool.not_false,joint]
  simpa only [second,values,add_zero,occ_real h₀,Complex.conj_ofReal,← Complex.ofReal_mul,
    block,Complex.re_sum,Complex.smul_re,Complex.ofReal_re] using he

end Axis

end XY.Square.Pulse
