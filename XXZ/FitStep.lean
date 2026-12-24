module

public import XXZ.OscFit

/-!
# Simultaneous approximation at a prescribed accuracy by a perturbed periodic ground vector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {L : ℕ} {m n : Table (Site L)} {ω η : State}
  {t K μ h E δ : ℝ} {S : Finset (Word Cell)} {ψ : Wave (Site L)}

structure Box (t K μ : ℝ) where
  L : ℕ
  v : Wave (Site L)
  h : ℝ
  F : Config (Site L) → ℝ
  ε : ℝ
  unit : mass v = 1
  real : Upper.Plain v
  nn : ∀ σ, 0 ≤ (v σ).re
  uniform : UniformWave v
  field : 0 < h
  bound : h ≤ ε
  small : Small F ε
  pos : (changed t K μ h L F).PosSemidef
  ground : changed t K μ h L F *ᵥ v = 0

def Box.state (p : Box t K μ) := inBox p.L p.v

theorem Box.bounded (p : Box t K μ) : p.state ∈ XY.bounded :=
  mem_bounded.mpr (inBox_bound p.unit)

def Near (p : Box t K μ) (ω : State) (S : Finset (Word Cell)) :=
  (amplitude ω).re ≤ (amplitude p.state).re + p.ε ∧
  densityEnergy t K μ p.state + boxPressure t K μ p.L ≤ 5*p.ε ∧
  penalty S ω p.state ≤ 5*p.ε

theorem near_of_fit (p : Box t K μ) (hw : Local ω) (he : 0 < p.ε) (hd : 0 < δ)
    (hf : p.h = δ * p.ε)
    (hu : fit t K μ p.h δ S ω p.state + boxPressure t K μ p.L ≤
        -2*p.h*(amplitude ω).re + p.h*p.ε)
    (hk : p.ε ≤ 1) : Near p ω S := by
  have hs : 0 ≤ penalty S ω p.state := sum_nonneg fun _ _ => sq_nonneg _
  have hz := XY.Square.UniformWave.lower p.uniform p.unit t K μ
  change -boxPressure t K μ p.L ≤ densityEnergy t K μ p.state at hz
  have hx := (Complex.abs_re_le_norm _).trans ((mem_bounded.mp p.bounded) [(0,false)])
  have hy := (Complex.abs_re_le_norm _).trans (hw.bound [(0,false)])
  change |(amplitude p.state).re| ≤ 1 at hx
  change |(amplitude ω).re| ≤ 1 at hy
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 p.field.le
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp hy).1 p.field.le
  have hc := mul_le_mul_of_nonneg_left hk p.field.le
  rw [fit,bare] at hu
  have hg : densityEnergy t K μ p.state + boxPressure t K μ p.L + δ * penalty S ω p.state ≤
      5*p.h := by linarith only [hu,ha,hb,hc]
  refine ⟨le_of_mul_le_mul_left ?_ p.field,?_,le_of_mul_le_mul_left ?_ hd⟩
  · linarith only [hu,hz,mul_nonneg hd.le hs,mul_pos p.field he]
  · linarith only [hg,mul_nonneg hd.le hs,p.bound]
  linarith only [hg,hz,hf]

theorem fit_large (hw : Minimizes t K μ ω) (hh : 0 < h) (δ : ℝ) (S : Finset (Word Cell))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, fit t K μ h δ S ω (approx ω L) + boxPressure t K μ L ≤
        -2*h*(amplitude ω).re + h*ε := by
  have hf := ((fit_cont t K μ h δ S ω).continuousAt.tendsto.comp (approx_limit hw.1)).add
    (box_pressure_limit t K μ)
  have hk : fit t K μ h δ S ω ω + pressure t K μ = -2*h*(amplitude ω).re := by
    simp [fit,bare,penalty,hw.pressure]
    ring
  rw [hk] at hf
  exact (hf.eventually (gt_mem_nhds (lt_add_of_pos_right _ (mul_pos hh he)))).mono
    fun _ hx => le_of_lt hx

theorem approximate (ht : 0 < t) (hw : Minimizes t K μ ω)
    (S : Finset (Word Cell)) {ε : ℝ} (he : 0 < ε) (hk : ε ≤ 1) (N : ℕ) :
    ∃ p : Box t K μ, N ≤ p.L ∧ p.ε = ε ∧ Near p ω S := by
  have hl := load_nn S
  let δ := ε / (1+load S)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ * (1+load S) = ε := div_mul_cancel₀ _ (by positivity)
  let h := δ * ε
  have hh : 0 < h := mul_pos hd he
  obtain ⟨L,hL,he'⟩ := ((eventually_ge_atTop N).and (fit_large hw hh δ S he)).exists
  obtain ⟨ψ,hψ,hr,hn,hv,hm⟩ := choose_box ht K μ hh.le δ S ω L
  obtain ⟨r,hg,hg'⟩ := hm.ground hψ
  let F := fun σ => cost δ S ω (image (pureMoments ψ)) L σ - r
  have hs : Small F ε := by
    intro i σ τ hst
    exact (cost_small hw.1.1 hm.1 hd.le S r i σ τ hst).trans (by linarith)
  have hb : h ≤ ε := by unfold h; nlinarith
  let p : Box t K μ := ⟨L,ψ,h,F,ε,hψ,hr,hn,hv,hh,hb,hs,hg,hg'⟩
  refine ⟨p,hL,rfl,near_of_fit p hw.1.1 he hd rfl ?_ hk⟩
  have hh := hm.2 (sampleBox ω L) (sampleBox_mem hw.1.1 _)
  rw [image_pure,average_eq_of_invariant L ψ hv,image_eq (uniform ω L)] at hh
  exact (add_le_add_left hh _).trans he'

end XY.Square.Selection
