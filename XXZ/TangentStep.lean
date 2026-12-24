module

public import XXZ.Slice

/-!
# A uniform first variation on compact sets of midpoint parameters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [TopologicalSpace ι] {X : Type} [Fintype X]
  {F H : ι → ℝ → Op X} {G K : ι → Op X}

structure First (F : ι → ℝ → Op X) (G : ι → Op X) : Prop where
  cont : Continuous (Function.uncurry F)
  der : ∃ H : ι → ℝ → Op X, Continuous (Function.uncurry H) ∧
    (∀ i t, HasDerivAt (F i) (H i t) t) ∧ (∀ i, H i 0 = G i)

namespace First

omit [Fintype X] in
theorem at_zero (h : First F G) (i : ι) : HasDerivAt (F i) (G i) 0 := by
  obtain ⟨_,_,hd,he⟩ := h.der
  rw [← he i]
  exact hd _ _

theorem const (hc : Continuous G) : First (fun i _ => G i) (fun _ => 0) :=
  ⟨hc.comp continuous_fst,_,continuous_const,fun _ _ => hasDerivAt_const _ _,fun _ => rfl⟩

omit [Fintype X] in
theorem congr (h : First F G) (he : ∀ i, G i = K i) : First F K := funext he ▸ h

theorem adj (h : First F G) : First (fun i t => (F i t)ᴴ) (fun i => (G i)ᴴ) := by
  obtain ⟨J,hc,hd,he⟩ := h.der
  exact ⟨h.cont.star,fun i t => star (J i t),hc.star,fun i t => (hd i t).star,
    fun i => by dsimp only; rw [he]; rfl⟩

theorem sub (h : First F G) (k : First H K) :
    First (fun i t => F i t - H i t) (fun i => G i - K i) := by
  obtain ⟨J,hc,hd,he⟩ := h.der
  obtain ⟨L,kc,kd,ke⟩ := k.der
  exact ⟨h.cont.sub k.cont,fun i t => J i t - L i t,hc.sub kc,fun i t => (hd i t).sub (kd i t),
    fun i => by dsimp only; rw [he,ke]⟩

theorem mul (h : First F G) (k : First H K) :
    First (fun i t => F i t * H i t) (fun i => G i * H i 0 + F i 0 * K i) := by
  obtain ⟨J,hc,hd,he⟩ := h.der
  obtain ⟨L,kc,kd,ke⟩ := k.der
  exact ⟨h.cont.mul k.cont,fun i t => J i t * H i t + F i t * L i t,
    (hc.mul k.cont).add (h.cont.mul kc),fun i t => (hd i t).fun_mul (kd i t),
    fun i => by dsimp only; rw [he,ke]⟩

theorem approx' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f j : ι → ℝ → E} {g : ι → E}
    (hc : Continuous (Function.uncurry j)) (hd : ∀ i t, HasDerivAt (f i) (j i t) t)
    (hg : ∀ i, j i 0 = g i) {S : Set ι} (hs : IsCompact S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ S, ‖f i t - f i 0 - t • g i‖ ≤ ε * t := by
  have hk : Continuous g := by
    rw [← funext hg]
    exact hc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨U,V,_,hv,hu,h₀,hl⟩ := generalized_tube_lemma hs (isCompact_singleton (x := (0:ℝ)))
    (isOpen_lt (hc.sub (hk.comp continuous_fst)).norm (continuous_const (y := ε))) (by
      rintro ⟨i,t⟩ ⟨_,ht⟩
      change t = 0 at ht
      simpa [Function.uncurry,ht,hg] using he)
  obtain ⟨δ,hδ,hh⟩ := Metric.isOpen_iff.mp hv 0 (h₀ rfl)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht i hi
  have hx := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => ((hd i x).sub ((hasDerivAt_id' x).smul_const (g i))).hasDerivWithinAt)
    (C := ε) (fun x hx => by
      have hxs : x ∈ V := hh (by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
        exact hx.2.trans_lt ht.2)
      have hb : ‖j i x - g i‖ < ε := hl (Set.mk_mem_prod (hu hi) hxs)
      simpa using hb.le) (Set.left_mem_Icc.mpr ht.1.le) (Set.right_mem_Icc.mpr ht.1.le)
  simpa [sub_right_comm,Real.norm_eq_abs,abs_of_pos ht.1] using hx

theorem approx (h : First F G) {S : Set ι} (hs : IsCompact S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ S, ‖F i t - F i 0 - t • G i‖ ≤ ε * t := by
  obtain ⟨J,hc,hd,hg⟩ := h.der
  exact approx' hc hd hg hs he

end First

end XY.Square.Pulse
