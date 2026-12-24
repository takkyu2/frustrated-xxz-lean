module

public import XXZ.Footprint

/-!
# Testing every translation-invariant minimizer by local operations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Matrix
variable {L : ℕ} {X U E : Type} [Fintype X] [Fintype U] [Fintype E]
  {t K μ : ℝ} {ω : State} {f : X ↪ Cell} {G : Graph X E} {v : U ↪ X}

def Allowed (t K μ : ℝ) (f : X ↪ Cell) (F : Op X) : Prop :=
  ∀ L, Even (L+3) → ∀ hi : Function.Injective (project L ∘ f),
    ∀ s, Separated (reduction L f hi) s →
      Lower (surplus t K μ L + ∑ i ∈ s, extendOp (tr (reduction L f hi) i) F)

theorem no_field (t K μ : ℝ) (f : X ↪ Cell) : Allowed t K μ f 0 := by
  intro L _ _ s _
  simpa using surplus_lower t K μ L

theorem extract {J B C F : Op X} {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ r, 0 < r → 0 ≤ readout ω f (adjust J B C F r c)) :
    0 ≤ readout ω f (dissipate J B F) := by
  let x := readout ω f (dissipate J B F)
  let y := readout ω f (remainder J B C)
  have hb : Tendsto (fun r => x+r*y) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add ((tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))).mul_const y)
  apply ge_of_tendsto hb
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have hs : 0 < scale r c := by unfold scale; positivity
  have h := ha r hr
  simp only [readout,adjust,moment_smul,moment_add,← Complex.ofReal_inv,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.add_re] at h
  have hx : 0 ≤ r*x+r^2*y := nonneg_of_mul_nonneg_right h (inv_pos.mpr hs)
  apply nonneg_of_mul_nonneg_right _ hr
  linarith

theorem test [Nonempty X] (hw : Minimizes t K μ ω) (hg : G.Lattice f) (hv : G.Interior v)
    (B : Op U) {F : Op X} (ha : Allowed t K μ f F) :
    0 ≤ readout ω f (dissipate (localH G t K μ) (extendOp v B) F) := by
  obtain ⟨C,c,hc,he⟩ := complete B
  apply extract (C := extendOp v C) hc
  intro r hr
  apply packed_limit hw
  intro L hL hi s hs
  apply many (f := tr (reduction L f hi)) (F := F) _ hs
  · intro w hw'
    exact ha L hL hi w (fun i h j k => hs _ (hw' h) _ (hw' k))
  intro i _
  exact enable _ _ _ _ _ _ _ hc hr he (split G _ _ hv (G.copy f hg hi i) _ _ _)

theorem zero_test [Nonempty X] (hw : Minimizes t K μ ω) (hg : G.Lattice f) (hv : G.Interior v)
    (B : Op U) : 0 ≤ readout ω f (dissipate (localH G t K μ) (extendOp v B) 0) :=
  test hw hg hv B (no_field _ _ _ _)

end XY.Square.Instrument
