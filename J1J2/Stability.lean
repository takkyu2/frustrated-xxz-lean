module

public import J1J2.Uniform

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

variable {ω : State} {g η a b : ℝ}

theorem Ground.rescale (h : Ground (1/2) η g ω) (he : 0 < η) :
    Ground ((1/2)/η) 1 g ω := by
  have hs (v : State) : η * physical ((1/2)/η) 1 g v = physical (1/2) η g v := by
    rw [physical_split,physical_split (1/2) η]
    field_simp
  refine ⟨h.1,fun v hv => le_of_mul_le_mul_left ?_ he⟩
  rw [hs,hs]
  exact h.2 _ hv

def Ordered (η : ℝ) (ω : State) :=
  (η < 1 → 1/2000 ≤ bX ω + bY ω) ∧
  (η = 1 → 1/2000 ≤ bX ω + bY ω + bZ ω) ∧
  (1 < η → 1/4000 ≤ bZ ω)

def PlaneBase :=
  ∀ K, 0 ≤ K → K < 1 → ∀ ω, Square.Minimizes (1/2) K (2*K) ω → 1/1000 ≤ condensate ω

def AxisBase :=
  ∀ t, 0 < t → t < 1/2 → ∀ ω, Square.Minimizes t 1 (2*1) ω → 1/2000 ≤ bz ω

theorem all_of_reference (hr : 81/10000 ≤ radiusSq) (hp : PlaneBase) (ha : AxisBase) :
    ∃ c δ : ℝ, 0 < c ∧ c ≤ 1/4 ∧ 0 < δ ∧ ∀ g, 0 ≤ g → g ≤ c →
      δ ≤ jump g ∧ ∀ η, 0 ≤ η → ∀ ω, Ground (1/2) η g ω → Ordered η ω := by
  have hpe : ∀ K, 0 ≤ K → K < 1 → ∀ ω, Ground (1/2) K 0 ω → 1/2000 < bX ω + bY ω := by
    intro K hK hK' ω hw
    rw [hw.plane_eq (by norm_num) hK]
    exact lt_of_lt_of_le (by norm_num) (hp K hK hK' _ hw.reference)
  have hax : ∀ t, 0 ≤ t → t < 1/2 → ∀ ω, Ground t 1 0 ω → 1/4000 < bZ ω := by
    intro t ht ht' ω hw
    rcases ht.eq_or_lt with he|he
    · subst t
      exact lt_of_lt_of_le (by norm_num) (strong_axis le_rfl (by norm_num)
        le_rfl (by norm_num) hw (by norm_num))
    rw [bz_eq hw.1]
    exact lt_of_lt_of_le (by norm_num) (ha t he ht' _ hw.reference)
  obtain ⟨a,δ,ha',hau,hd,hj⟩ := jump_of_reference (by linarith)
  obtain ⟨b,hb,hbu,h⟩ := small_interval ((uniform_iso hr (by norm_num : (1:ℝ)/2000 < 81/10000)).and
    ((uniform_plane le_rfl hr hpe (by norm_num)).and (uniform_axis le_rfl hr hax (by norm_num))))
  refine ⟨min a b,δ,by positivity,(min_le_left _ _).trans hau,hd,fun g hg hgu =>
    ⟨hj _ hg (hgu.trans (min_le_left _ _)),?_⟩⟩
  have hh := h g hg (hgu.trans (min_le_right _ _))
  intro η he ω hw
  refine ⟨fun he' => hh.2.1 η ⟨he,he'.le⟩ _ hw.1 he' hw,?_,?_⟩
  · rintro rfl; exact hh.1 _ hw
  intro hgt
  have hη : 0 < η := by linarith
  have hu : (1/2)/η < 1/2 := (div_lt_iff₀ hη).mpr (by linarith)
  exact hh.2.2 _ ⟨by positivity,hu.le⟩ _ hw.1 hu (hw.rescale hη)

theorem plane_local (hr : 81/10000 ≤ radiusSq) :
    ∀ᶠ K in 𝓝 (1:ℝ), K < 1 → ∀ ω, Ground (1/2) K 0 ω → 1/200 < bX ω + bY ω := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨k,hk,h⟩ := exists_seq_forall_of_frequently hn
  simp only [not_forall,exists_prop,not_lt] at h
  choose v hv he using fun n => (h n).2
  obtain ⟨ω,hw,j,hj,hv'⟩ := Square.ti_compact.tendsto_subseq (x:=v) (fun i => (hv i).1)
  have hk' := hk.comp hj.tendsto_atTop
  have hm := ground_limit tendsto_const_nhds hk' tendsto_const_nhds hv'
    (Eventually.of_forall fun i => hv (j i))
  have ht := plane_continuity hv' hw (tendsto_const_nhds (x:=(1/2:ℝ))) hk'
    (tendsto_const_nhds (x:=(0:ℝ))) (by norm_num) (by norm_num)
    ((hk'.eventually (lt_mem_nhds zero_lt_one)).mono fun i hi =>
      ⟨by norm_num,hi.le,le_rfl,hv (j i)⟩)
  have hb : bX ω + bY ω ≤ 1/200 := le_of_tendsto ht (Eventually.of_forall fun i => he (j i))
  have hd : 0 ≤ dev 0 ω := ge_of_tendsto (dev_limit hv' tendsto_const_nhds)
    (Eventually.of_forall fun i => sub_nonneg.mpr ((hv (j i)).plane_rate
      (by simpa using (h (j i)).1)))
  linarith only [hb,limit_plane hr hm hd]

theorem axis_local (hr : 81/10000 ≤ radiusSq) :
    ∀ᶠ t in 𝓝 ((1:ℝ)/2), t < 1/2 → ∀ ω, Ground t 1 0 ω → 1/400 < bZ ω := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨k,hk,h⟩ := exists_seq_forall_of_frequently hn
  simp only [not_forall,exists_prop,not_lt] at h
  choose v hv he using fun n => (h n).2
  obtain ⟨ω,hw,j,hj,hv'⟩ := Square.ti_compact.tendsto_subseq (x:=v) (fun i => (hv i).1)
  have hk' := hk.comp hj.tendsto_atTop
  have hm := ground_limit hk' tendsto_const_nhds tendsto_const_nhds hv'
    (Eventually.of_forall fun i => hv (j i))
  have ht := longitudinal_continuity hv' hw hk' (tendsto_const_nhds (x:=(1:ℝ)))
    (tendsto_const_nhds (x:=(0:ℝ))) (by norm_num) (by norm_num)
    ((hk'.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono fun i hi =>
      ⟨hi.le,by norm_num,le_rfl,hv (j i)⟩)
  have hb : bZ ω ≤ 1/400 := le_of_tendsto ht (Eventually.of_forall fun i => he (j i))
  have hd : dev 0 ω ≤ 0 := le_of_tendsto (dev_limit hv' tendsto_const_nhds)
    (Eventually.of_forall fun i => sub_nonpos.mpr ((hv (j i)).axis_rate
      (by linarith only [(h (j i)).1])))
  linarith only [hb,limit_axis hr hm hd]

theorem lower_interval {P : ℝ → Prop} (hb : 0 < b) (h : ∀ᶠ x in 𝓝 b, P x) :
    ∃ a, 0 < a ∧ a < b ∧ ∀ x, a ≤ x → x < b → P x := by
  obtain ⟨r,hr,hb'⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨max (b/2) (b-r/2),lt_of_lt_of_le (by positivity) (le_max_left _ _),
    max_lt (by linarith) (by linarith),fun x hx hx' => ?_⟩
  apply hb'
  rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hx')]
  linarith only [hr,(max_le_iff.mp hx).2]

/-- The single unfrustrated isotropic order floor implies stronger quantitative order bounds and a
positive derivative jump in a common neighborhood of (g = 0, η = 1). -/
theorem neighborhood_of_reference (hr : 81/10000 ≤ radiusSq) :
    ∃ c ε δ : ℝ, 0 < c ∧ c ≤ 1/4 ∧ 0 < ε ∧ ε ≤ 1/2 ∧ 0 < δ ∧
      ∀ g, 0 ≤ g → g ≤ c → δ ≤ jump g ∧
      ∀ η, |η-1| ≤ ε → ∀ ω, Ground (1/2) η g ω →
        (η < 1 → 1/200 ≤ bX ω + bY ω) ∧
        (η = 1 → 1/125 ≤ bX ω + bY ω + bZ ω) ∧ (1 < η → 1/400 ≤ bZ ω) := by
  obtain ⟨a,ha,ha',hp⟩ := lower_interval zero_lt_one (plane_local hr)
  obtain ⟨b,hb,hb',hz⟩ := lower_interval (by norm_num : (0:ℝ)<1/2) (axis_local hr)
  obtain ⟨c,δ,hc,hcu,hd,hj⟩ := jump_of_reference (by linarith)
  obtain ⟨d,hd',_,h⟩ := small_interval ((uniform_iso hr (by norm_num : (1:ℝ)/125 < 81/10000)).and
    ((uniform_plane ha.le hr (fun k h l => hp k h l l) (by norm_num)).and (uniform_axis hb.le hr (fun k h l => hz k h l l) (by norm_num))))
  let ε := min (1-a) (1/2-b)
  have he : 0 < ε := lt_min (sub_pos.mpr ha') (sub_pos.mpr hb')
  refine ⟨min c d,ε,δ,by positivity,(min_le_left _ _).trans hcu,he,
    (min_le_right _ _).trans (by linarith),hd,fun g hg hgu =>
      ⟨hj _ hg (hgu.trans (min_le_left _ _)),?_⟩⟩
  have hh := h g hg (hgu.trans (min_le_right _ _))
  intro η hη ω hw
  rw [abs_le] at hη
  have hx : a ≤ η := by linarith only [hη.1,show ε ≤ 1-a from min_le_left _ _]
  refine ⟨fun hlt => hh.2.1 η ⟨hx,hlt.le⟩ _ hw.1 hlt hw,?_,?_⟩
  · rintro rfl; exact hh.1 _ hw
  intro hgt
  have h0 := ha.trans_le hx
  have hu : (1/2)/η < 1/2 := (div_lt_iff₀ h0).mpr (by linarith)
  have hl : b ≤ (1/2)/η := by
    rw [le_div_iff₀ h0]
    nlinarith only [hη.2,show ε ≤ 1/2-b from min_le_right _ _,
      mul_nonneg (sub_nonneg.mpr hb'.le) (sub_nonneg.mpr hgt.le),hgt]
  exact hh.2.2 _ ⟨hl,hu.le⟩ _ hw.1 hu (hw.rescale h0)

end FrustratedXXZ
