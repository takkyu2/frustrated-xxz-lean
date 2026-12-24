module

public import XXZ.Refund

/-!
# Polarized reference state and occupation differences
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

structure Region (t K μ : ℝ) : Prop where
  pos : 0 < t
  upper : K ≤ 2*t
  lower : -2*t < K
  ordered : 0 < M t K μ

theorem Region.bound (h : Region t K μ) : |K| ≤ 2*t := abs_le.mpr ⟨by linarith [h.lower],h.upper⟩

structure Good (t K μ : ℝ) (ω : State) : Prop where
  aligned : ∃ η, AlignedState t K μ η ∧ ω = turnY η
  flat : Zflat t K μ ω

theorem Good.minimum (h : Good t K μ ω) : Minimizes t K μ ω := by
  obtain ⟨η,ha,rfl⟩ := h.aligned
  exact turn_min ha.minimum

theorem Good.zeroX (h : Good t K μ ω) (ht : 0 < t) (i : Cell) :
    Silent t K μ ω (exciter true i) := by
  obtain ⟨η,ha,rfl⟩ := h.aligned
  exact turn_silent ha ht i

theorem Good.equation (h : Good t K μ ω) (ht : 0 < t) (i : Cell) (d : Bool) :
    toll t K μ i d ω = residue t K μ (diff false i (i+step d)) ω := by
  have hx := ((h.zeroX ht i).add (h.zeroX ht (i+step d))).residue_eq h.minimum
    (mate_drive i (i+step d))
  rw [toll,h.flat i d,show residue _ _ _ (mate i (i+step d)) _ = 0 from hx]
  ring

theorem Good.nn (h : Good t K μ ω) (ht : 0 < t) (i : Cell) (d : Bool) :
    0 ≤ toll t K μ i d ω := by
  rw [h.equation ht]
  exact (residue_bounds h.minimum (diff_drive ..).patch).1

structure Reference (t K μ : ℝ) (ω : State) : Prop extends Good t K μ ω where
  extreme : Extremal t K μ ω
  max : ordinate ω = M t K μ

theorem top_extremal (h : Region t K μ) (hw : Minimizes t K μ ω)
    (he : transverse ω = M t K μ) : Extremal t K μ ω := by
  obtain ⟨η,hη,hh,_⟩ := M_attained t K μ
  have hx : ω = η := Upper.maximizer_unique h.pos h.bound ⟨hw,he⟩ ⟨hη.1,hh⟩
  rwa [hx]

theorem Region.reference (h : Region t K μ) : ∃ ω, Reference t K μ ω := by
  obtain ⟨η,ha,hv⟩ := aligned_max h.pos K μ
  have he : Extremal t K μ (turnY η) :=
    (top_extremal h ha.minimum hv).phase (by simp)
  have hm := (turn_ord ha.minimum).trans hv
  have hn : amplitude (turnY η) ≠ 0 := by
    intro hz
    rw [ordinate_eq he.1.1.1,hz] at hm
    simp at hm
    exact h.ordered.ne hm
  have hu : Leads t K μ 0 (2*0) 0 1 (fun _ => 0) (turnY η) := by
    intro ξ hh
    simpa [densityEnergy,hm] using ordinate_le hh
  exact ⟨turnY η,⟨⟨⟨η,ha,rfl⟩,hu.flat h.pos (inside h.pos h.upper h.lower 0) one_pos
    (Plays.zero _ _ _) he hn⟩,he,hm⟩⟩

theorem Region.cut (h : Region t K μ) (hw : Minimizes t K μ ω) (i : Cell) (d : Bool) :
    toll t K μ i d ω ≤ 3072*(M t K μ - ordinate ω) := by
  have hb := (closed_control h.pos h.bound μ).all h.pos (by norm_num) hw i d
  unfold toll
  linarith only [hb,(residue_bounds hw (mate_drive i (i+step d)).patch).1,
    (residue_bounds hw (jump_drive i (i+step d)).patch).1]

theorem Region.rigid (h : Region t K μ) (i : Cell) :
    ∀ s, 0 < s → score t K μ (bill t K μ i) s = s*M t K μ + 0 := by
  have hc := bill_test t K μ i
  obtain ⟨η,hη⟩ := h.reference
  apply (hc.support h.pos h.upper h.lower).rigid
  filter_upwards [eventually_ge_atTop (6144:ℝ)] with s hs
  refine le_antisymm (ceiling ?_) ?_
  · intro ω hw
    rw [bill,Fintype.sum_bool]
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (ordinate_le hw)),
      h.cut hw i true,h.cut hw i false]
  have he := hc.bounded.test hη.minimum s
  rw [hη.max] at he
  exact (add_le_add le_rfl (sum_nonneg fun d _ => hη.nn h.pos i d)).trans he

theorem Region.cap (h : Region t K μ) (hw : Minimizes t K μ ω) (i : Cell) :
    bill t K μ i ω ≤ 0 := by
  have he := (show Tendsto (fun s : ℝ => s) (𝓝[>] (0:ℝ)) (𝓝 0) from
    nhdsWithin_le_nhds).mul_const (M t K μ - ordinate ω)
  rw [zero_mul] at he
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hh := (bill_test t K μ i).bounded.test hw s
  rw [h.rigid i s hs] at hh
  linarith only [hh]


end Iso

end XY.Square.Pulse
