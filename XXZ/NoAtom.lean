module

public import XXZ.LowFit

/-!
# Elimination of the zero-energy component by a local static test
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset

variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

variable {N : Form} {T : Average} {f g : Curve} {v : ℝ}


theorem Extends.nn (h : Extends N T) : 0 ≤ N 1 :=
  (h.nonneg _ (Modest.const 1) (fun _ _ => zero_le_one)).trans_eq h.one

theorem Extends.square_bound (h : Extends N T) (hf : Modest f) :
    (T f)^2 ≤ (N 1 + 1) * T (test f) := by
  let u := N 1 + 1
  have hu : 0 < u := add_pos_of_nonneg_of_pos h.nn zero_lt_one
  have he : T ((2*u*T f) • f - (T f)^2 • (1:Curve)) ≤ T (u^2 • test f) := by
    apply h.mono ((hf.scale _).sub ((Modest.const 1).scale _)) (hf.cost.scale _)
    intro x hx
    change 2*u*T f*f x - (T f)^2*1 ≤ u^2*((1+x)*(f x)^2)
    linarith only [sq_nonneg (u*f x-T f),mul_nonneg hx (sq_nonneg (u*f x))]
  rw [map_sub,map_smul,map_smul,map_smul,h.one,smul_eq_mul,smul_eq_mul,smul_eq_mul] at he
  apply le_of_mul_le_mul_left _ hu
  unfold u at *
  linarith only [he,sq_nonneg (T f)]

theorem Extends.transfer (h : Extends N T) (hf : Modest f) (p : P) :
    N (X*p^2) ≤ 2*(T (weighted f) + T (test (f - model p))) := by
  rw [← h.agrees,← map_add,← smul_eq_mul (2:ℝ),← map_smul]
  refine h.mono (Modest.poly _) ((hf.weightCost.add (hf.sub (Modest.poly _)).cost).scale _) ?_
  intro x hx
  rw [eval_mul,eval_X,eval_pow]
  change x * (p.eval x)^2 ≤ 2*(x*(f x)^2 + (1+x)*(f x-p.eval x)^2)
  linarith only [mul_nonneg hx (sq_nonneg (2*f x - p.eval x)),sq_nonneg (f x - p.eval x)]

def Static (N : Form) (a : ℝ) := ∀ p : P, (N p)^2 ≤ a * N (X*p^2)

theorem Fit.static (h : Extends N T) (hf : Fit T f) (ha : 0 ≤ a) (hk : Static N a) :
    (T f)^2 ≤ 4*a*T (weighted f) := by
  apply le_of_forall_pos_le_add
  intro ε he
  let b := 2*(N 1+1)+4*a
  have hb : 0 < b := by unfold b; have := h.nn; positivity
  obtain ⟨p,hp⟩ := hf.2 (ε/b) (by positivity)
  have hh := h.square_bound (hf.1.sub (show Modest (model p) from Modest.poly _))
  unfold model at hh
  rw [map_sub,h.agrees] at hh
  have hu := h.transfer hf.1 p
  rw [le_div_iff₀' hb] at hp
  unfold b at hp
  unfold model at hp hu
  linarith only [hp,hh,hk p,mul_le_mul_of_nonneg_left hu ha,sq_nonneg (T f - 2*N p)]

theorem Realizes.no_atom (h : Realizes N L T) (ha : 0 ≤ a) (hk : Static N a) :
    Tendsto (fun n => T (low n)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => T (low n)^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => (h.fit_low n).static h.ext ha hk) ?_
    simpa only [mul_zero] using h.ext.low_zero.const_mul (4*a)
  simpa only [Real.sqrt_zero] using hh.sqrt.congr (fun n =>
    Real.sqrt_sq (h.ext.low_bounds n).1)

end XY.Square.Spectral
