module

public import XXZ.FirstLaw

/-!
# Quadratic response inequalities on the limiting Lie algebra
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {v : Trial ι} {l : Filter ι} {u : Ultrafilter ι}
    {w : Observer} {G A B : BulkOp} {d : ℕ} {a : ℝ}

structure Passive (G : BulkOp) (w : Observer) : Prop where
  source : LocalSum G
  self : star G = G
  fixed : ∀ A, LocalSum A → w (comm G A) = 0
  cost : ∀ A, LocalSum A → star A = -A → w (bracket (comm G A) A) ≤ 0
  bound : ∀ A d b, (∀ L, Budget d b (A L)) → |w A| ≤ b

theorem one_side {a b C : ℝ} (h : ∀ᶠ s in 𝓝[>] (0:ℝ), s*a + s^2/2*b ≤ C*s^3) :
    a ≤ 0 ∧ (a = 0 → b ≤ 0) := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  constructor
  · have hh : Tendsto (fun s => C*s^2 - s/2*b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using ((ht.pow 2).const_mul C).sub ((ht.div_const 2).mul_const b)
    apply ge_of_tendsto hh
    filter_upwards [h,self_mem_nhdsWithin] with s hs hp
    change 0 < s at hp
    apply le_of_mul_le_mul_left _ hp
    linarith
  rintro rfl
  have hh : Tendsto (fun s => 2*C*s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ht.const_mul (2*C)
  apply ge_of_tendsto hh
  filter_upwards [h,self_mem_nhdsWithin] with s hs hp
  change 0 < s at hp
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith

variable [l.NeBot]

theorem Watches.adj (h : Watches v l w) (ha : LocalSum A) : w (star A) = w A := by
  refine tendsto_nhds_unique (h _ ha.adj) ((h _ ha).congr' ?_)
  filter_upwards with i
  simp only [Trial.read,mean,Pi.star_apply,star_eq_conjTranspose,
    (show Rep _ from ensemble_family (v.unit i)).adj,Complex.conj_re]

theorem Watches.skew (h : Watches v l w) (hg : LocalSum G)
    (hw : Tendsto (v.loss G) l (𝓝 0)) (ha : LocalSum A) (hs : star A = -A) :
    w (bracket A G) = 0 ∧ w (bracket (comm G A) A) ≤ 0 := by
  obtain ⟨_,hc⟩ := h.first hg hw ha hs
  obtain ⟨_,hk⟩ := h.first hg hw ha.neg (by rw [star_neg,hs])
  have hn := (one_side hk).1
  rw [show bracket (-A) G = -bracket A G by unfold bracket; noncomm_ring,map_neg] at hn
  have he := (one_side hc).1.antisymm (neg_nonpos.mp hn)
  rw [show bracket (comm G A) A = bracket A (bracket A G) by
    rw [comm_apply]; unfold bracket; noncomm_ring]
  exact ⟨he,(one_side hc).2 he⟩

theorem Watches.passive (h : Watches v l w) (hg : LocalSum G) (hs : star G = G)
    (hw : Tendsto (v.loss G) l (𝓝 0)) : Passive G w := by
  refine ⟨hg,hs,?_,fun _ ha hq => (h.skew hg hw ha hq).2,fun _ _ _ hb => h.budget hb⟩
  intro A ha
  have hv := (h.skew hg hw (ha.sub ha.adj)
    (by rw [star_sub,star_star,neg_sub])).1
  rw [show bracket (A - star A) G = bracket A G + star (bracket A G) by
    rw [bracket_star,hs]; unfold bracket; noncomm_ring,
    map_add,h.adj (ha.br hg)] at hv
  rw [comm_apply,swap,map_neg]
  linarith

end XY.Square.Pulse
