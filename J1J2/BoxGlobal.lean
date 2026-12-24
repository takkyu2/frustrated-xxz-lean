module

public import J1J2.BoxChart

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset TorusWindow

namespace FiniteOrder

variable {L : ℕ} {t K g : ℝ} {ω : State} {ψ : Wave (Site L)}

variable {ε : ℝ}

theorem plane (hr : 81/10000 ≤ radiusSq) (hp : PlaneBase) (he : 0 < ε) :
    ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧ c ≤ 1/4 ∧
      ∀ L ≥ L₀, Even (L+3) → ∀ g K, 0 ≤ g → g ≤ c → 0 ≤ K → K ≤ 1 →
        ∀ ψ : Wave (Site L), TorusGround (1/2) K g ψ → 1/2000-ε ≤ magnet false ψ := by
  let P (L : ℕ) (g _ : ℝ) (ψ : Wave (Site L)) := 0 ≤ dev g (inBox L ψ) → 1/2000-ε ≤ magnet false ψ
  have h : ∀ {N : ℕ → ℕ} {G X : ℕ → ℝ} {φ : ∀ n, Wave (Site (N n))} {x : ℝ} {w : State},
      x ∈ Set.Icc 0 1 → (0:ℝ) ≤ 0 → Tendsto X atTop (𝓝 x) → Tendsto G atTop (𝓝 0) →
      Boxes N φ (fun _ => 1/2) X G → converges φ w →
      (∀ n, ¬ P (N n) (G n) (X n) (φ n)) → False := by
    intro N G X φ x w hx _ hX hG b hw hn
    simp only [P,not_forall,exists_prop,not_le] at hn
    have hm := b.minimum hw tendsto_const_nhds hX hG
    have ht := (b.components hw tendsto_const_nhds hX hG (by norm_num) (by norm_num)).1
    have hb : bX w ≤ 1/2000-ε := le_of_tendsto ht
      (Eventually.of_forall fun n => (hn n).2.le)
    have hxy := Surface.equal_xy b hw
    rcases hx.2.eq_or_lt with rfl|hlt
    · have hd : 0 ≤ dev 0 w := ge_of_tendsto (dev_limit hw hG)
        (Eventually.of_forall fun i => (hn i).1)
      linarith only [hb,hxy,he,limit_plane hr hm hd]
    have hβ := hp x hx.1 hlt _ hm.reference
    rw [← hm.plane_eq (by norm_num) hx.1] at hβ
    linarith only [hb,hxy,he,hβ]
  obtain ⟨c,M,hc,hu,ha⟩ := compact (P:=P) (u:=fun _ => 1/2) (v:=id) (d:=fun _ => 0)
    (B:=1) continuous_const h
  exact ⟨c,M,hc,hu,fun L hl hl' g K hg hu' hk hk' ψ hψ => ha L hl hl' g K hg hu' ⟨hk,hk'⟩
    hc.le (by norm_num) hk ψ hψ ((sign hl' hg (hu'.trans_lt (hu.trans_lt (by norm_num))) hk hψ).1 hk')⟩

theorem axis (hr : 81/10000 ≤ radiusSq) (ha : AxisBase) (he : 0 < ε) :
    ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧ c ≤ 1/4 ∧
      ∀ L ≥ L₀, Even (L+3) → ∀ g K, 0 ≤ g → g ≤ c → 1 ≤ K →
        ∀ ψ : Wave (Site L), TorusGround (1/2) K g ψ → 1/2000-ε ≤ magnet true ψ := by
  let P (L : ℕ) (g _ : ℝ) (ψ : Wave (Site L)) := dev g (inBox L ψ) ≤ 0 → 1/2000-ε ≤ magnet true ψ
  have h : ∀ {N : ℕ → ℕ} {G X : ℕ → ℝ} {φ : ∀ n, Wave (Site (N n))} {x : ℝ} {w : State},
      x ∈ Set.Icc 0 (1/2) → (0:ℝ) ≤ 0 → Tendsto X atTop (𝓝 x) → Tendsto G atTop (𝓝 0) →
      Boxes N φ X (fun _ => 1) G → converges φ w →
      (∀ n, ¬ P (N n) (G n) (X n) (φ n)) → False := by
    intro N G X φ x w hx _ hX hG b hw hn
    simp only [P,not_forall,exists_prop,not_le] at hn
    have hm := b.minimum hw hX tendsto_const_nhds hG
    have ht := b.full_limit (q:=true) hw hX tendsto_const_nhds hG (by norm_num) zero_lt_one
    rw [z_twist] at ht
    have hb : bZ w ≤ 1/2000-ε := le_of_tendsto ht
      (Eventually.of_forall fun n => (hn n).2.le)
    rcases hx.2.eq_or_lt with rfl|hlt
    · have hd : dev 0 w ≤ 0 := le_of_tendsto (dev_limit hw hG)
        (Eventually.of_forall fun i => (hn i).1)
      linarith only [hb,he,limit_axis hr hm hd]
    rcases hx.1.eq_or_lt with h0|hp
    · subst x
      linarith only [hb,he,strong_axis le_rfl zero_lt_one le_rfl (by norm_num) hm (by norm_num)]
    rw [bz_eq hm.1] at hb
    linarith only [hb,he,ha x hp hlt _ hm.reference]
  obtain ⟨c,M,hc,hu,hm⟩ := compact (P:=P) (u:=id) (v:=fun _ => 1) (d:=fun _ => 0)
    (B:=1/2) continuous_const h
  refine ⟨c,M,hc,hu,?_⟩
  intro L hl hl' g K hg hu' hk ψ hψ
  have hK := zero_lt_one.trans_le hk
  have ht : 0 < (1/2)/K := by positivity
  have hv : (1/2)/K ≤ 1/2 := (div_le_iff₀ hK).mpr (by linarith only [hk])
  exact hm L hl hl' g _ hg hu' ⟨ht.le,hv⟩ hc.le ht zero_le_one ψ (rescale hK hψ)
    ((sign hl' hg (hu'.trans_lt (hu.trans_lt (by norm_num))) hK.le hψ).2 hk)

/-- A single torus-size threshold holds uniformly across the entire half-line η ≥ 0,
with no restriction linking the side length to the anisotropy. -/
theorem all (hr : 81/10000 ≤ radiusSq) (hp : PlaneBase) (ha : AxisBase) (he : 0 < ε) :
    ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧ c ≤ 1/4 ∧
      ∀ L ≥ L₀, Even (L+3) → ∀ g K, 0 ≤ g → g ≤ c → 0 ≤ K →
        ∀ ψ : Wave (Site L), TorusGround (1/2) K g ψ →
          magnet false ψ = magnetY ψ ∧ (K = 1 → magnet false ψ = magnet true ψ) ∧
          (K ≤ 1 → 1/2000-ε ≤ magnet false ψ) ∧ (1 ≤ K → 1/2000-ε ≤ magnet true ψ) := by
  obtain ⟨c,N,hc,hu,h⟩ := plane hr hp he
  obtain ⟨d,M,hd,_,h'⟩ := axis hr ha he
  refine ⟨min c d,max N M,by positivity,(min_le_left _ _).trans hu,?_⟩
  intro L hl hl' g K hg hu' hk ψ hψ
  have hg' := hu'.trans (min_le_left _ _)
  have hv := hg'.trans_lt (hu.trans_lt (by norm_num : (1:ℝ)/4 < 1/2))
  exact ⟨xy hl' (by norm_num) hk hg hv hψ,fun e => xz hl' hg hv (e ▸ hψ),
    fun e => h L ((le_max_left _ _).trans hl) hl' g K hg hg' hk e ψ hψ,
    fun e => h' L ((le_max_right _ _).trans hl) hl' g K hg (hu'.trans (min_le_right _ _)) e ψ hψ⟩

end FiniteOrder
end FrustratedXXZ
