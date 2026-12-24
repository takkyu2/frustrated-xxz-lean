module

public import XXZ.FarSilent
public import XXZ.Conditional
public import XXZ.HalfCorr

/-!
# Pointwise spatial coherence from vanishing stationary gradients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r R ε : ℝ}

variable {d : Bool}

variable {C : Spot}

variable {η ξ : State} {x y : Cell}



theorem both_dots (h : Minimizes t K μ ω) {x y : Cell} (he : x ≠ y) :
    dot t K μ ω (exciter true x) (exciter true y) +
    dot t K μ ω (exciter false x) (exciter false y) = 4 * pair ω x y := by
  have hp : (ω [(x,false),(y,true)]).re = (ω [(x,true),(y,false)]).re :=
    local_holes_pair h.1.1 he
  rw [excite_dot h,dot]
  simp only [exciter,Bool.false_eq_true,ite_false,star_sub,letter_adj,Bool.not_false,
    Bool.not_true,sub_mul,mul_sub,map_sub,read_letters h,Complex.add_re,pair,hp]
  ring

theorem NoGrad.flat (hg : NoGrad t K μ) (h : Minimizes t K μ ω) :
    Instrument.Flat (oneBody ω) := by
  intro y
  have he (d) := (hg ω h d (-y) 0).far h (diff_drive d (-y) 0)
  have hh := ((he true).add (he false)).div_const 4
  rw [add_zero,zero_div] at hh
  apply hh.congr'
  have hn (u : Cell) : ∀ᶠ x in cofinite, u ≠ x :=
    (show ∀ᶠ x in cofinite, x ≠ u from (Set.finite_singleton u).compl_mem_cofinite).mono fun x hx => Ne.symm hx
  filter_upwards [hn (-y),hn 0] with x hx hz
  simp only [dot_sub]
  have hs : pair ω (-y) x = oneBody ω (x+y) := by
    simpa using! pair_shift h.1 (-y) (x+y)
  change _ = oneBody ω (x+y) - pair ω 0 x
  rw [← hs]
  linarith only [both_dots h hx,both_dots h hz]

theorem NoGrad.pair_limit (hg : NoGrad t K μ) (ht : 0 < t) (h : Minimizes t K μ ω) :
    Tendsto (corr ω 0) cofinite (𝓝 (condensate ω : ℂ)) := by
  have hl := (hg.flat h).limit (oneBody_kernel h.1)
  have hc : Gram.weight (oneBody ω) = condensate ω := by
    simp only [Gram.weight,condensate,square_window h.1]
  rw [hc] at hl
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hl).congr'
    (Eventually.of_forall fun x => (Instrument.corr_real ht h x).symm)

theorem coherence (ht : 0 < t) (hk : |K| < 2*t) (h : Minimizes t K μ ω) :
    Tendsto (corr ω 0) cofinite (𝓝 (((M t K μ)^2/4 : ℝ) : ℂ)) := by
  have hg := (Selection.closed_control ht hk.le μ).noGrad ht hk (by norm_num)
  rw [← (Selection.plane_agreement ht hk μ).M_sq h]
  exact hg.pair_limit ht h


end XY.Square.Pulse
