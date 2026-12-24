module

public import XXZ.PayLimit
public import XXZ.HalfStrip

/-!
# Positive dynamic response along every half-filled bulk sequence with condensation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square


open Set
variable {t K ν P : ℝ} {ω : State}

theorem center_bound (h : Bulk t K (2*K) ω) (ht : 0 < t) (hk : 0 ≤ K) (hν : 0 < ν)
    (hp : ResponseAt t K (2*K) ω ν P) : t * condensate ω ≤ 2*t*G ω - 2*P := by
  obtain ⟨N,φ,hN,hg,hw⟩ := h
  let b := fun i => ProbeBox.pure ht (hg i)
  have hb : Exhausts b := pure_exhausts ht hN hg
  have hm : Matches b ω := ⟨hb,fun w _ => tendsto_pi_nhds.mp hw w⟩
  exact Dynamic.response_lower ht hk hν hb hw (hp b hm)

theorem Bulk.center_profile (h : Bulk t K (2*K) ω) (ht : 0 < t) (hk : 0 ≤ K) :
    ∃ (f : ℝ → ℝ) (D : ℝ), MonotoneOn f (Ioi 0) ∧
      (∀ ν, 0 < ν → D ≤ f ν ∧ f ν ≤ 2*t*G ω ∧
        ∀ (N : ℕ → ℕ) (φ : ∀ i, Wave (Site (N i))), Tendsto N atTop atTop →
          (∀ i, Ground t K (2*K) (N i) (φ i)) →
          (∀ w, charge w = 0 → Tendsto (fun n => inBox (N n) (φ n) w) atTop (𝓝 (ω w))) →
          ∀ a, Tendsto (fun n => kubo t K (2*K) a ν (N n) (φ n)) atTop (𝓝 (f ν))) ∧
      Tendsto f (𝓝[>] 0) (𝓝 D) ∧ t * condensate ω ≤ D ∧ D ≤ 2*t*G ω := by
  obtain ⟨p,hp⟩ := h.response_function ht
  let f := fun ν => 2*t*G ω - 2*p ν
  have hm : MonotoneOn f (Ioi 0) := by
    intro u hu v hv huv
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      ((hp u hu).antitone (hp v hv) ht h hu huv) (by norm_num)) _
  have hb (ν : ℝ) (hν : 0 < ν) : t * condensate ω ≤ f ν ∧ f ν ≤ 2*t*G ω :=
    ⟨center_bound h ht hk hν (hp ν hν),
      sub_le_self _ (mul_nonneg (by norm_num) ((hp ν hν).bounds ht hν h).1)⟩
  obtain ⟨D,hd,hD⟩ := right_limit hm (fun ν hν => (hb ν hν).1)
  have hl (ν : ℝ) (hν : 0 < ν) : D ≤ f ν := by
    apply le_of_tendsto hd
    filter_upwards [Ioc_mem_nhdsGT hν] with y hy
    exact hm hy.1 hν hy.2
  exact ⟨f,D,hm,fun ν hν => ⟨hl ν hν,(hb ν hν).2,
    fun _ _ hN hg hw => (hp ν hν).limit ht hν hN hg hw⟩,hd,hD,
    (hl 1 one_pos).trans (hb 1 one_pos).2⟩

theorem center_eventual (ht : 0 < t) (hk : 0 ≤ K) {c : ℝ}
    (hc : ∀ ω, Minimizes t K (2*K) ω → c < condensate ω) (hν : 0 < ν) :
    ∀ᶠ L in atTop, ∀ ψ, Ground t K (2*K) L ψ → ∀ a, t*c < kubo t K (2*K) a ν L ψ := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨N,hN,he⟩ := exists_seq_forall_of_frequently hn
  push Not at he
  choose φ hg a ha using he
  obtain ⟨ω,hw,u,hu,hω⟩ := bulk_subseq N φ hN hg
  obtain ⟨f,D,_,hf,_,hD,_⟩ := hw.center_profile ht hk
  have hb : t*c < f ν := (mul_lt_mul_of_pos_left (hc ω (bulk_minimizes ht hw)) ht).trans_le
    (hD.trans (hf ν hν).1)
  have hl := (hf ν hν).2.2 (N ∘ u) (fun i => φ (u i)) (hN.comp hu.tendsto_atTop)
    (fun i => hg (u i)) (fun w _ => tendsto_pi_nhds.mp hω w) false
  obtain ⟨i,hi⟩ := (hl.eventually (lt_mem_nhds hb)).exists
  have hd := ha (u i)
  rw [(hg _).axis_kubo ht] at hd
  exact hi.not_ge hd

theorem positive_center :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t K, 0 < t → 0 ≤ K → K < δ*t →
      1/50 < M t K (2*K) ∧
      (∀ ω, Minimizes t K (2*K) ω → 1/10000 < condensate ω) ∧
      ∀ ν : ℝ, 0 < ν → ∀ᶠ L in atTop, ∀ ψ, Ground t K (2*K) L ψ →
        ∀ a, t/10000 < kubo t K (2*K) a ν L ψ := by
  obtain ⟨δ,hd,h⟩ := Instrument.strip
  refine ⟨δ,hd,fun t K ht hk he => ?_⟩
  obtain ⟨hm,hc⟩ := h t K ht hk he
  exact ⟨hm,hc,fun ν hν => by simpa only [mul_one_div] using center_eventual ht hk hc hν⟩

end XY.Square
