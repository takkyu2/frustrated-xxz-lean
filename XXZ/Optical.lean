module

public import XXZ.Probes

/-!
# The optical order of limits along every neutral thermodynamic limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

open Set

variable {t K μ ν u v P Q : ℝ} {L : ℕ} {ψ : Wave (Site L)} {ω : State}

theorem Ground.source_kubo (hg : Ground t K μ L ψ) (ht : 0 < t) (hν : 0 < ν) (a : Bool) :
    kubo t K μ a ν L ψ =
      2*t*G (inBox L ψ)-2*((ProbeBox.pure ht hg).lines a).response ν := by
  rw [hg.kubo_eq ht hν,hg.response hν]
  change _ = 2*t*G (inBox L ψ)-2*(hg.toField.lines a).response ν
  rw [hg.toField.lines_response hν,gap_zero_field]

theorem Ground.axis_kubo (hg : Ground t K μ L ψ) (ht : 0 < t) (ν : ℝ) (a : Bool) :
    kubo t K μ a ν L ψ = kubo t K μ false ν L ψ := by
  cases a
  · rfl
  exact hg.kubo_axes ht ν false

def ResponseAt (t K μ : ℝ) (ω : State) (ν P : ℝ) : Prop :=
  ∀ (b : ℕ → ProbeBox t K μ), Matches b ω →
    Tendsto (fun i => ((b i).lines false).response ν) atTop (𝓝 P)

theorem ResponseAt.limit (hp : ResponseAt t K μ ω ν P) (ht : 0 < t) (hν : 0 < ν)
    {N : ℕ → ℕ} {φ : ∀ i, Wave (Site (N i))} (hN : Tendsto N atTop atTop)
    (hg : ∀ i, Ground t K μ (N i) (φ i))
    (hw : ∀ w, charge w = 0 → Tendsto (fun n => inBox (N n) (φ n) w) atTop (𝓝 (ω w)))
    (a : Bool) : Tendsto (fun n => kubo t K μ a ν (N n) (φ n)) atTop (𝓝 (2*t*G ω - 2*P)) := by
  let b := fun n => ProbeBox.pure ht (hg n)
  have hb : Matches b ω := ⟨pure_exhausts ht hN hg,hw⟩
  have he := (hb.axis.const_mul (2*t)).sub ((hp _ hb).const_mul 2)
  apply he.congr'
  filter_upwards with n
  rw [(hg n).axis_kubo ht,(hg n).source_kubo ht hν]
  rfl

theorem Bulk.representative (h : Bulk t K μ ω) (ht : 0 < t) :
    ∃ b : ℕ → ProbeBox t K μ, Matches b ω := by
  obtain ⟨N,φ,hN,hg,hw⟩ := h
  exact ⟨_,pure_exhausts ht hN hg,fun w _ => tendsto_pi_nhds.mp hw w⟩

theorem Bulk.response_function (h : Bulk t K μ ω) (ht : 0 < t) :
    ∃ f : ℝ → ℝ, ∀ ν, 0 < ν → ResponseAt t K μ ω ν (f ν) := by
  obtain ⟨b,hb⟩ := h.representative ht
  have he (ν : ℝ) : ∃ P, 0 < ν → ResponseAt t K μ ω ν P := by
    by_cases hν : 0 < ν
    · obtain ⟨P,hp⟩ := hb.response_exists hν false
      exact ⟨P,fun _ => hp⟩
    exact ⟨0,fun h => (hν h).elim⟩
  choose f hf using he
  exact ⟨f,hf⟩

theorem ResponseAt.bounds (hp : ResponseAt t K μ ω ν P) (ht : 0 < t) (hν : 0 < ν)
    (h : Bulk t K μ ω) : 0 ≤ P ∧ 2*P ≤ 2*t*G ω := by
  obtain ⟨b,hb⟩ := h.representative ht
  refine ⟨ge_of_tendsto (hp _ hb) (Eventually.of_forall fun i => Lines.nonneg _ _),?_⟩
  obtain ⟨N,φ,hN,hg,hw⟩ := h
  apply sub_nonneg.mp
  exact ge_of_tendsto (hp.limit ht hν hN hg (fun w _ => tendsto_pi_nhds.mp hw w) false)
    (Eventually.of_forall fun i => ((hg i).kubo_bound ht hν false).1)

theorem ResponseAt.antitone (hp : ResponseAt t K μ ω u P) (hq : ResponseAt t K μ ω v Q)
    (ht : 0 < t) (h : Bulk t K μ ω) (hu : 0 < u) (huv : u ≤ v) : Q ≤ P := by
  obtain ⟨b,hb⟩ := h.representative ht
  exact le_of_tendsto_of_tendsto (hq _ hb) (hp _ hb)
    (Eventually.of_forall fun _ => Lines.decreasing _ hu huv)

theorem Bulk.profile (h : Bulk t K μ ω) (ht : 0 < t) :
    ∃ (f : ℝ → ℝ) (D : ℝ), MonotoneOn f (Ioi 0) ∧
      (∀ ν, 0 < ν → D ≤ f ν ∧ f ν ≤ 2*t*G ω ∧
        ∀ (N : ℕ → ℕ) (φ : ∀ i, Wave (Site (N i))), Tendsto N atTop atTop →
          (∀ i, Ground t K μ (N i) (φ i)) →
          (∀ w, charge w = 0 → Tendsto (fun n => inBox (N n) (φ n) w) atTop (𝓝 (ω w))) →
          ∀ a, Tendsto (fun n => kubo t K μ a ν (N n) (φ n)) atTop (𝓝 (f ν))) ∧
      Tendsto f (𝓝[>] 0) (𝓝 D) ∧ 0 ≤ D ∧ D ≤ 2*t*G ω := by
  obtain ⟨p,hp⟩ := h.response_function ht
  let f := fun ν => 2*t*G ω - 2*p ν
  have hm : MonotoneOn f (Ioi 0) := by
    intro u hu v hv huv
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      ((hp u hu).antitone (hp v hv) ht h hu huv) (by norm_num)) _
  have hb (ν : ℝ) (hν : 0 < ν) : 0 ≤ f ν ∧ f ν ≤ 2*t*G ω :=
    ⟨sub_nonneg.mpr ((hp ν hν).bounds ht hν h).2,
      sub_le_self _ (mul_nonneg (by norm_num) ((hp ν hν).bounds ht hν h).1)⟩
  obtain ⟨D,hd,hD⟩ := right_limit hm (fun ν hν => (hb ν hν).1)
  have hl (ν : ℝ) (hν : 0 < ν) : D ≤ f ν := by
    apply le_of_tendsto hd
    filter_upwards [Ioc_mem_nhdsGT hν] with y hy
    exact hm hy.1 hν hy.2
  exact ⟨f,D,hm,fun ν hν => ⟨hl ν hν,(hb ν hν).2,
    fun _ _ hN hg hw => (hp ν hν).limit ht hν hN hg hw⟩,hd,hD,
    (hl 1 one_pos).trans (hb 1 one_pos).2⟩

theorem Agree.optical (ha : Agree t K μ) (ht : 0 < t) (hw : Minimizes t K μ ω) :
    ∃ D, (∀ k, Optical t K μ k D) ∧ 0 ≤ D ∧ D ≤ 2*t*G ω := by
  obtain ⟨η,hη⟩ := exists_bulk t K μ
  have hm := bulk_minimizes ht hη
  obtain ⟨f,D,_,hf,hd,hD,hb⟩ := hη.profile ht
  have he : G η = G ω := congrArg Complex.re (ha η ω hm hw [(0,true),(step false,false)] rfl)
  rw [he] at hb
  refine ⟨D,fun k => ⟨f,?_,hd⟩,hD,hb⟩
  intro ν hν ε heps
  by_contra hh
  rw [not_eventually] at hh
  obtain ⟨N,hN,hn⟩ := exists_seq_forall_of_frequently hh
  push Not at hn
  choose φ hg hl using hn
  have hc := ((pure_exhausts ht hN hg).matches ha hm).neutral
  have htend := (hf ν hν).2.2 N φ hN hg hc k
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp htend ε heps).exists
  rw [Real.dist_eq] at hi
  exact (not_lt.mpr (hl i)) hi

end XY.Square
