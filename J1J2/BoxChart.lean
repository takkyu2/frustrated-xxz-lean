module

public import J1J2.BoxSign

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset TorusWindow

namespace FiniteOrder

variable {L : ℕ} {t K g : ℝ} {ω : State} {ψ : Wave (Site L)}

/-- Uniform finite-torus bounds over a compact one-parameter chart in x;
the auxiliary constraint d(x) ≤ c covers either the whole chart or a shrinking neighborhood of a chosen anisotropy. -/
theorem compact {u v d : ℝ → ℝ} {B : ℝ} (hd : Continuous d)
    {P : ∀ L : ℕ, ℝ → ℝ → Wave (Site L) → Prop}
    (h : ∀ {N : ℕ → ℕ} {G X : ℕ → ℝ} {φ : ∀ n, Wave (Site (N n))} {x : ℝ} {w : State},
      x ∈ Set.Icc 0 B → d x ≤ 0 → Tendsto X atTop (𝓝 x) → Tendsto G atTop (𝓝 0) →
      Boxes N φ (u ∘ X) (v ∘ X) G → converges φ w →
      (∀ n, ¬ P (N n) (G n) (X n) (φ n)) → False) :
    ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧ c ≤ 1/4 ∧
      ∀ L ≥ L₀, Even (L+3) → ∀ g x, 0 ≤ g → g ≤ c → x ∈ Set.Icc 0 B → d x ≤ c →
        0 < u x → 0 ≤ v x → ∀ ψ : Wave (Site L), TorusGround (u x) (v x) g ψ → P L g x ψ := by
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+4)
  have hr (n) : 0 < r n := by unfold r; positivity
  have hr' (n) : r n ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have h0 : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop)
  by_contra hf
  push Not at hf
  choose M hM he G X hg hu hx hz ht hk φ hφ hbad using fun n => hf (r n) n (hr n) (hr' n)
  have hG : Tendsto G atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h0 hg hu
  obtain ⟨p,hp,j,hj,hw⟩ := (isCompact_Icc.prod bounded_compact).tendsto_subseq
    (x:=fun n => (X n,inBox (M n) (φ n)))
    (fun n => ⟨hx n,mem_bounded.mpr (inBox_bound (hφ n).1)⟩)
  have hN : Tendsto M atTop atTop := tendsto_atTop_mono hM tendsto_id
  have hh : d p.1 ≤ 0 := le_of_tendsto_of_tendsto
    (hd.continuousAt.tendsto.comp hw.fst_nhds) (h0.comp hj.tendsto_atTop)
    (Eventually.of_forall fun n => hz (j n))
  have hb : Boxes (M ∘ j) (fun n => φ (j n)) (u ∘ (X ∘ j)) (v ∘ (X ∘ j)) (G ∘ j) :=
    ⟨hN.comp hj.tendsto_atTop,fun n => he (j n),fun n => ht (j n),fun n => hk (j n),
      fun n => hg (j n),fun n => (hu _).trans_lt ((hr' _).trans_lt (by norm_num)),fun n => hφ (j n)⟩
  exact h (X:=X ∘ j) (w:=p.2) hp.1 hh hw.fst_nhds (hG.comp hj.tendsto_atTop)
    hb hw.snd_nhds (fun n => hbad (j n))

end FiniteOrder
end FrustratedXXZ
