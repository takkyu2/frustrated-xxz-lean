module

public import J1J2.CuspGap

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

variable {ω : State} {t K g a b : ℝ}

theorem limit_plane (hr : 81/10000 ≤ radiusSq)
    (hw : Ground (1/2) 1 0 ω) (h : 0 ≤ dev 0 ω) :
    54/10000 ≤ bX ω + bY ω := by
  obtain ⟨D,hd,he⟩ := gap_source (by linarith)
  unfold dev at h
  rw [he _ hw] at h
  have hz := nonneg_of_mul_nonneg_right h hd
  linarith only [hr,hz,isotropic_sum hw]

theorem limit_axis (hr : 81/10000 ≤ radiusSq)
    (hw : Ground (1/2) 1 0 ω) (h : dev 0 ω ≤ 0) :
    27/10000 ≤ bZ ω := by
  obtain ⟨D,hd,he⟩ := gap_source (by linarith)
  unfold dev at h
  rw [he _ hw] at h
  have hz := nonpos_of_mul_nonpos_right h hd
  linarith only [hr,hz]

/-- Uniformity is taken before choosing the anisotropy or the state. -/
theorem compact_stability {P : ℝ → ℝ → State → Prop}
    (h : ∀ {x : ℝ} {u : State} {r y : ℕ → ℝ} {v : ℕ → State}, x ∈ Set.Icc a b →
      TI u → Tendsto r atTop (𝓝 0) → Tendsto y atTop (𝓝 x) → Tendsto v atTop (𝓝 u) →
      (∀ n, 0 ≤ r n ∧ y n ∈ Set.Icc a b ∧ TI (v n) ∧ ¬P (r n) (y n) (v n)) → False) :
    ∀ᶠ g in 𝓝[≥] (0:ℝ), ∀ x ∈ Set.Icc a b, ∀ ω, TI ω → P g x ω := by
  by_contra hn
  rw [not_eventually] at hn
  have hf := hn.and_eventually (self_mem_nhdsWithin (s:=Set.Ici (0:ℝ)))
  obtain ⟨r,hr,hx⟩ := exists_seq_forall_of_frequently hf
  simp only [not_forall,exists_prop] at hx
  choose y hy using fun n => (hx n).1
  choose v hv using fun n => (hy n).2
  obtain ⟨p,hp,j,hj,he⟩ := (isCompact_Icc.prod Square.ti_compact).tendsto_subseq
    (x:=fun i => (y i,v i)) (fun i => ⟨(hy i).1,(hv i).1⟩)
  exact h hp.1 hp.2 ((hr.mono_right nhdsWithin_le_nhds).comp hj.tendsto_atTop)
    he.fst_nhds he.snd_nhds (fun n => ⟨(hx _).2,(hy _).1,hv (j n)⟩)

theorem uniform_plane (ha : 0 ≤ a) (hr : 81/10000 ≤ radiusSq)
    (href : ∀ K, a ≤ K → K < 1 → ∀ ω, Ground (1/2) K 0 ω → b < bX ω + bY ω)
    (hb : b < 54/10000) :
    ∀ᶠ g in 𝓝[≥] (0:ℝ), ∀ K ∈ Set.Icc a 1, ∀ ω, TI ω →
      (K < 1 → Ground (1/2) K g ω → b ≤ bX ω + bY ω) := by
  apply compact_stability
  intro K ω r y v hK hw hr' hy hv h
  simp only [not_forall,exists_prop,not_le] at h
  have hh (n) := (h n).2.2.2.2.1
  have hm := ground_limit tendsto_const_nhds hy hr' hv (Eventually.of_forall hh)
  have ht := plane_continuity hv hw (tendsto_const_nhds (x:=(1/2:ℝ))) hy hr'
    (by norm_num) (by norm_num)
    (Eventually.of_forall fun i => ⟨by norm_num,ha.trans (h i).2.1.1,(h i).1,hh i⟩)
  have hle : bX ω + bY ω ≤ b := le_of_tendsto ht (Eventually.of_forall fun i => (h i).2.2.2.2.2.le)
  rcases hK.2.eq_or_lt with he|he
  · subst K
    have hd : 0 ≤ dev 0 ω := ge_of_tendsto (dev_limit hv hr')
      (Eventually.of_forall fun i => sub_nonneg.mpr ((hh i).plane_rate
        (by simpa using (h i).2.2.2.1)))
    exact (hb.trans_le (limit_plane hr hm hd)).not_ge hle
  · exact (href K hK.1 he ω hm).not_ge hle

theorem uniform_axis (ha : 0 ≤ a) (hr : 81/10000 ≤ radiusSq)
    (href : ∀ t, a ≤ t → t < 1/2 → ∀ ω, Ground t 1 0 ω → b < bZ ω)
    (hb : b < 27/10000) :
    ∀ᶠ g in 𝓝[≥] (0:ℝ), ∀ t ∈ Set.Icc a (1/2), ∀ ω, TI ω →
      (t < 1/2 → Ground t 1 g ω → b ≤ bZ ω) := by
  apply compact_stability
  intro t ω r y v ht hw hr' hy hv h
  simp only [not_forall,exists_prop,not_le] at h
  have hh (n) := (h n).2.2.2.2.1
  have hm := ground_limit hy tendsto_const_nhds hr' hv (Eventually.of_forall hh)
  have hp := longitudinal_continuity hv hw hy (tendsto_const_nhds (x:=(1:ℝ))) hr'
    (by norm_num) (by norm_num)
    (Eventually.of_forall fun i => ⟨ha.trans (h i).2.1.1,by norm_num,(h i).1,hh i⟩)
  have hle : bZ ω ≤ b := le_of_tendsto hp (Eventually.of_forall fun i => (h i).2.2.2.2.2.le)
  rcases ht.2.eq_or_lt with he|he
  · subst t
    have hd : dev 0 ω ≤ 0 := le_of_tendsto (dev_limit hv hr')
      (Eventually.of_forall fun i => sub_nonpos.mpr ((hh i).axis_rate
        (by linarith only [(h i).2.2.2.1])))
    exact (hb.trans_le (limit_axis hr hm hd)).not_ge hle
  · exact (href t ht.1 he ω hm).not_ge hle

theorem uniform_iso (hr : 81/10000 ≤ radiusSq) (hb : b < 81/10000) :
    ∀ᶠ g in 𝓝[≥] (0:ℝ), ∀ ω, Ground (1/2) 1 g ω → b ≤ bX ω + bY ω + bZ ω := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨r,hr',hfail⟩ := exists_seq_forall_of_frequently hn
  simp only [not_forall,exists_prop,not_le] at hfail
  choose v hv he using hfail
  obtain ⟨ω,hw,j,hj,hw'⟩ := Square.ti_compact.tendsto_subseq (x:=v) (fun i => (hv i).1)
  have hs := hr'.comp hj.tendsto_atTop
  have hl := hs.mono_right nhdsWithin_le_nhds
  have hm := ground_limit tendsto_const_nhds tendsto_const_nhds hl hw'
    (Eventually.of_forall fun i => hv (j i))
  have hh : ∀ᶠ i in atTop, 0 ≤ (1/2:ℝ) ∧ 0 ≤ (1:ℝ) ∧ 0 ≤ r (j i) ∧
      Ground (1/2) 1 (r (j i)) (v (j i)) :=
    (hs.eventually self_mem_nhdsWithin).mono fun i hi => ⟨by norm_num,by norm_num,hi,hv _⟩
  have hx := plane_continuity hw' hw (tendsto_const_nhds (x := (1/2:ℝ)))
    (tendsto_const_nhds (x := (1:ℝ))) hl (by norm_num) (by norm_num) hh
  have hz := longitudinal_continuity hw' hw (tendsto_const_nhds (x := (1/2:ℝ)))
    (tendsto_const_nhds (x := (1:ℝ))) hl (by norm_num) (by norm_num) hh
  have hle : bX ω + bY ω + bZ ω ≤ b := le_of_tendsto (hx.add hz)
    (Eventually.of_forall fun i => (he (j i)).le)
  rw [isotropic_sum hm] at hle
  exact hb.not_ge (hr.trans hle)

end FrustratedXXZ
