module

public import XXZ.Envelope

/-!
# Closure of the exponential envelope under thermodynamic and perturbative limits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric

variable {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ} {f : ℝ → ℝ}

theorem envelope_of_limit (h : BoundedNear l F right)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) right)
    (he : ∀ x : ℝ, 0 < x → Tendsto (fun i => ‖F i x‖) l (𝓝 (Real.exp (f x))))
    (hc : ∀ z ∈ right, ∀ b > f z.re, ∀ᶠ i in l, ‖F i z‖ ≤ Real.exp b) :
    Envelope f := by
  obtain ⟨u,G,hu,hG,ht⟩ := normal open_right h hd
  refine ⟨G,hG,?_,fun x hx => tendsto_nhds_unique (ht x (real_mem hx) |>.norm)
    ((he x hx).mono_left hu)⟩
  intro z hz
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (Real.continuous_exp.continuousWithinAt (x := f z.re) (s := Set.Ioi (f z.re))) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact le_of_tendsto (ht z hz |>.norm) ((hc z hz b hb).filter_mono hu)

omit [l.NeBot] in
theorem bounded_of_exp (hc : ∀ R : ℝ, 0 < R → ∃ C, ∀ᶠ i in l,
    ∀ z ∈ right, ‖z‖ ≤ R → ‖F i z‖ ≤ Real.exp C) :
    BoundedNear l F right := by
  intro z hz
  obtain ⟨r,hr,hs⟩ := isOpen_iff.mp open_right z hz
  obtain ⟨C,hC⟩ := hc (r + ‖z‖) (by positivity)
  refine ⟨r,hr,hs,Real.exp C,?_⟩
  filter_upwards [hC] with i hi w hw
  have h1 : ‖w - z‖ < r := mem_ball_iff_norm.mp hw
  apply hi _ (hs hw)
  exact (norm_le_norm_sub_add w z).trans (add_le_add_left h1.le _)

theorem Envelope.limit {a : ι → ℝ → ℝ}
    (ha : ∀ i, Envelope (a i))
    (ht : ∀ x, 0 < x → Tendsto (fun i => a i x) l (𝓝 (f x)))
    (hc : ∀ R : ℝ, 0 < R → ∃ C, ∀ᶠ i in l, ∀ x : ℝ, 0 < x → x ≤ R → a i x ≤ C) :
    Envelope f := by
  unfold Envelope at ha
  choose G hd hb he using ha
  refine envelope_of_limit (F := G) (l := l) (bounded_of_exp ?_)
    (Eventually.of_forall hd) ?_ ?_
  rotate_left
  · intro x hx
    simp only [he _ x hx]
    exact Real.continuous_exp.continuousAt.tendsto.comp (ht x hx)
  · intro z hz b hzb
    filter_upwards [(ht z.re hz).eventually (gt_mem_nhds hzb)] with i hi
    exact (hb i z hz).trans (Real.exp_le_exp.mpr (le_of_lt hi))
  intro R hR
  obtain ⟨C,hC⟩ := hc R hR
  refine ⟨C,?_⟩
  filter_upwards [hC] with i hi z hz hzr
  exact (hb i z hz).trans (Real.exp_le_exp.mpr
    (hi z.re hz ((Complex.re_le_norm z).trans hzr)))

theorem Envelope.mono_limit {a : ι → ℝ → ℝ}
    (ha : ∀ i, Envelope (a i))
    (ht : ∀ x, 0 < x → Tendsto (fun i => a i x) l (𝓝 (f x)))
    (hm : ∀ i, MonotoneOn (a i) (Set.Ioi 0)) : Envelope f := by
  apply Envelope.limit ha ht
  intro R hr
  refine ⟨f R + 1,?_⟩
  filter_upwards [(ht _ hr).eventually (gt_mem_nhds (by linarith : f R < f R + 1))]
    with i hi x hx hxR
  exact (hm i hx hr hxR).trans (le_of_lt hi)

end XY.Square.Ray
