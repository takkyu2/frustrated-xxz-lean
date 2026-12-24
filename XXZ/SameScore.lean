module

public import XXZ.ScoreBound
public import XXZ.Probes

/-!
# Passing the finite pressure estimate to maximal transverse states
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Finset Switch

variable {t K μ h E c ε : ℝ} {L : ℕ} {φ : Wave (Site L)} {ω η : State}

theorem probe_upper (t K μ : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ b : ProbeBox t K μ, N ≤ b.L → b.h ≤ 1/(N+1:ℝ) →
      2*(amplitude b.state).re ≤ M t K μ + ε := by
  by_contra! hn
  choose b hb hh hx using hn
  have hu : Exhausts b :=
    ⟨tendsto_atTop_mono hb tendsto_id,
      squeeze_zero (fun n => (b n).range.1) hh tendsto_one_div_add_atTop_nhds_zero_nat⟩
  obtain ⟨ξ,hξ,u,hu,hlim⟩ := hu.sublimit
  have ha := Complex.continuous_re.continuousAt.tendsto.comp
    (continuous_amplitude.continuousAt.tendsto.comp hlim)
  have hl : M t K μ + ε ≤ 2*(amplitude ξ).re :=
    ge_of_tendsto' (ha.const_mul 2) fun n => (hx (u n)).le
  have hr := hξ.le_M
  rw [transverse_eq hξ.1.1] at hr
  linarith only [hl,hr,he]

theorem sample_bias (hw : TI ω) (L : ℕ) :
    bias L (sampleBox ω L) = volume L * (amplitude ω).re := by
  have he (x z : Site L) :
      ω (relabel (liftSite L) (relabel (Equiv.addLeft z).toEmbedding [(x,false)])) =
        amplitude ω := by
    simpa [amplitude] using hw.2 (liftSite L (z+x)) [(0,false)]
  simp only [bias,sampleBox,block_apply,pull_apply,he,block_const,sum_const,card_univ,
    volume,nsmul_eq_mul]

theorem slack_estimate (hg : FieldGround t K μ h E L φ) (hu : UniformWave φ)
    (hw : Minimizes t K μ ω) (hm : transverse ω = M t K μ) :
    slack t K μ h E L (sampleBox ω L) ≤ excess t K μ ω L +
      h*(2*(amplitude (inBox L φ)).re - M t K μ) := by
  have hh := hg.value hu
  have he := UniformWave.lower hu hg.unit t K μ
  rw [transverse_eq hw.1.1] at hm
  rw [slack,sample_total,sample_bias hw.1,excess,sub_div,sub_div,
    mul_div_cancel_left₀ _ (volume_pos L).ne']
  rw [show h*(2*(volume L*(amplitude ω).re))/volume L = h*M t K μ by
    rw [← hm]; field_simp [(volume_pos L).ne']]
  linarith only [hh,he]

theorem common_close (ht : 0 < t) (hw : Minimizes t K μ ω) (hm : transverse ω = M t K μ)
    (hv : Minimizes t K μ η) (hn : transverse η = M t K μ) (hc : 0 < c) :
    ∃ h : ℝ, 0 < h ∧ ∀ᶠ L : ℕ in atTop, ∃ E φ,
      FieldGround t K μ h E L φ ∧ UniformWave φ ∧
      Close t K μ h E c L (sampleBox ω L) ∧ Close t K μ h E c L (sampleBox η L) := by
  obtain ⟨N,hN⟩ := probe_upper t K μ (half_pos hc)
  let h := 1 / ((N:ℝ)+1)
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have hp := (excess_zero hw).eventually (gt_mem_nhds (mul_pos hh (half_pos hc)))
  have hq := (excess_zero hv).eventually (gt_mem_nhds (mul_pos hh (half_pos hc)))
  refine ⟨h,hh,?_⟩
  filter_upwards [eventually_ge_atTop N,hp,hq] with L hl ha hb
  obtain ⟨E,φ,hg,hu⟩ := uniform_field ht K μ hh.le L
  let b : ProbeBox t K μ := ⟨L,h,E,φ,hg,hu,hh.le,hh'⟩
  have he : 2*(amplitude (inBox L φ)).re ≤ M t K μ + c/2 := hN b hl le_rfl
  refine ⟨E,φ,hg,hu,⟨sampleBox_mem hw.1.1 _,uniform _ _,?_⟩,
    ⟨sampleBox_mem hv.1.1 _,uniform _ _,?_⟩⟩
  · exact (slack_estimate hg hu hw hm).trans (by linarith only [ha,mul_le_mul_of_nonneg_left he hh.le])
  · exact (slack_estimate hg hu hv hn).trans (by linarith only [hb,mul_le_mul_of_nonneg_left he hh.le])

theorem same_score (ht : 0 < t) (hk : |K| ≤ 2*t)
    (hw : Minimizes t K μ ω) (hm : transverse ω = M t K μ)
    (hv : Minimizes t K μ η) (hn : transverse η = M t K μ)
    {X : Type} [Fintype X] (f : X ↪ Cell) (s : Finset X) :
    Diag.mean (pull f ω) (score s) = Diag.mean (pull f η) (score s) := by
  let F := fun v : State => Diag.mean (pull f v) (score s)
  have hc : Continuous F := by unfold F Diag.mean Diag.prob Diag.entry pull; fun_prop
  have he := ((hc.tendsto ω).comp (approx_limit hw.1)).sub
    ((hc.tendsto η).comp (approx_limit hv.1))
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  change |F ω - F η| = 0
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  obtain ⟨c,hc',hb⟩ := uniform_concentration s.card hε
  obtain ⟨a,ha,hb'⟩ := common_close ht hw hm hv hn hc'
  apply le_of_tendsto he.abs
  filter_upwards [hb',project_eventually_injective f] with L h hL
  obtain ⟨E,φ,hg,hu,h₁,h₂⟩ := h
  let g : X ↪ Site L := ⟨project L ∘ f,hL⟩
  have hx (v : State) (hl : TI v) :
      F (approx v L) = Diag.mean (sampleBox v L) (score (s.map g)) := by
    have hp : pull f (approx v L) = pull g (sampleBox v L) := by
      funext w
      rw [pull_apply,approx,relabel_comp]
      rfl
    unfold F
    rw [hp,Diag.mean_pull (ensemble_family (sampleBox_mem hl.1 _))]
    simp_rw [show score (s.map g) = _ from funext (score_map g s)]
  change |F (approx ω L) - F (approx η L)| ≤ ε
  rw [hx ω hw.1,hx η hv.1]
  exact hb ht.le hk ha hg hu h₁ h₂ _ (card_map ..)

end XY.Square.Upper
