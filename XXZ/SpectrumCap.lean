module

public import XXZ.SpectrumRule

/-!
# Cutoff infrared estimates for every positive cosine power
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

def part (j L : ℕ) (S : Site L → ℝ) := (∑ p, max 0 (gamma p)^j * S p)/volume L

theorem unit_cap (hj : 1 ≤ j) (hy : x ≤ 1) (hs : 0 ≤ s)
    (hm : 4*(1-x)*s^2 ≤ A+B*x) (hr : 0 < r) (n : ℕ)
    (hc : 0 ≤ C) (hw : 0 ≤ y) (he : 1-y ≤ C*(1-x)) :
    4*r*(max 0 x^j*s-y*s-C/((n:ℝ)+1)*s) ≤
      (r^2+A)*charge j n x + B*charge (j+1) n x := by
  rcases le_total x 0 with hx|hx
  · simp only [charge,max_eq_left hx,zero_pow (by omega : j ≠ 0),zero_pow (Nat.succ_ne_zero j),
      zero_mul,mul_zero,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr ((sub_nonpos.mpr (mul_nonneg hw hs)).trans (by positivity)))
  have hi : x^n*x^j-y ≤ C/((n:ℝ)+1) := by
    have hu := mul_le_mul_of_nonneg_right he (pow_nonneg hx n)
    have ht := mul_le_mul_of_nonneg_left (clip hx hy n) hc
    have hl := mul_le_mul_of_nonneg_left (pow_le_one₀ hx hy (n := n)) hw
    have hv := mul_le_mul_of_nonneg_left (pow_le_one₀ hx hy (n:=j)) (pow_nonneg hx n)
    rw [div_eq_mul_one_div C]
    linarith only [hu,ht,hl,hv]
  simp only [charge,max_eq_right hx,pow_succ x j]
  have hf := mul_le_mul_of_nonneg_left (factor_bound hx hy hm r n) (pow_nonneg hx j)
  linear_combination hf + 4*r*s*hi

theorem cap {S : Site L → ℝ} {f : Cell → ℝ} {F : Finset Cell}
    (h : Profile S f A B) (hj : 1 ≤ j) (hr : 0 < r) (n : ℕ) (hc : 0 ≤ C)
    (hw : ∀ p : Site L, 1-test F p ≤ C * (1-gamma p)) :
    4*r*(part j L S - Gram.square f F - C/((n:ℝ)+1)*f 0) ≤
      (r^2+A)*avg L (charge j n) + B*avg L (charge (j+1) n) := by
  have hh := sum_le_sum (s := univ) fun p _ =>
    unit_cap hj (gamma_hi p) (h.pos p) (h.bound p) hr n hc (test_nonneg F p) (hw p)
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,h.origin,h.window] at hh
  rw [avg,avg,part]
  have hv := volume_pos L
  field_simp at hh ⊢
  linarith only [hh]

def Earned (j : ℕ) (f : Cell → ℝ) (A B D : ℝ) :=
  ∃ (l : ℕ → ℕ) (u : ℕ → Cell → ℝ) (a b d : ℕ → ℝ) (S : ∀ i, Site (l i) → ℝ),
    Tendsto l atTop atTop ∧ Tendsto u atTop (𝓝 f) ∧ Tendsto a atTop (𝓝 A) ∧
    Tendsto b atTop (𝓝 B) ∧ Tendsto d atTop (𝓝 D) ∧
    ∀ᶠ i in atTop, Profile (S i) (u i) (a i) (b i) ∧ d i ≤ part j (l i) (S i)

theorem fixed {f : Cell → ℝ} {F : Finset Cell} (h : Earned j f A B D)
    (hj : 1 ≤ j) (hr : 0 < r) (n : ℕ) (hc : 0 ≤ C)
    (hw : ∀ {L} (p : Site L), 1-test F p ≤ C * (1-gamma p)) :
    4*r*(D - Gram.square f F - C/((n:ℝ)+1)*f 0) ≤
      (r^2+A)*fee j n + B*fee (j+1) n := by
  obtain ⟨l,u,a,b,d,S,hl,hu,ha,hb,hd,hp⟩ := h
  have h1 := (sum_limit hj n).comp hl
  have h2 := (sum_limit (j:=j+1) (by omega) n).comp hl
  have hv : Continuous (fun v : (Cell → ℝ) × ℝ =>
      4*r*(v.2 - Gram.square v.1 F - C/((n:ℝ)+1)*v.1 0)) := by
    unfold Gram.square Gram.cross
    fun_prop
  refine le_of_tendsto_of_tendsto (hv.continuousAt.tendsto.comp (hu.prodMk_nhds hd))
    (((ha.const_add (r^2)).mul h1).add (hb.mul h2)) ?_
  filter_upwards [hp] with i hi
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub hi.2 le_rfl) le_rfl)
    (by positivity : 0 ≤ 4*r)) (cap hi.1 hj hr n hc hw)

end XY.Square.Momentum.Spectrum
