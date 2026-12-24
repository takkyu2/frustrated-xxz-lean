module

public import XXZ.SpectrumScore

/-!
# Matching both sum rules to a single selected infrared estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

variable {P Q : Trial} {k : Bool}

def valueAt (P : Trial) (q : Bool) (d : ℝ) (ω : State) :=
  merit P q d ω P.m P.n

set_option maxHeartbeats 1200000 in
theorem score_limit (hf : Fits P q k j) {l : ℕ → ℕ} {u : ℕ → State}
    (hl : Tendsto l atTop atTop) (hw : Tendsto u atTop (𝓝 ω)) (d : ℝ) :
    Tendsto (fun i => merit P q d (u i) (avg (l i) P.y) (avg (l i) (fun x => P.y x*x)))
      atTop (𝓝 (valueAt P q d ω)) :=
  by
    have hc : ContinuousAt (fun v : State × ℝ × ℝ => merit P q d v.1 v.2.1 v.2.2)
        (ω,P.m,P.n) := (merit_cont P q d).continuousAt
    have h₁ := hw.prodMk_nhds ((hf.zeroth.comp hl).prodMk_nhds (hf.first.comp hl))
    have h₂ := hc.tendsto.comp h₁
    simp only [Function.comp_def] at h₂
    exact h₂

theorem match_scores (h : Selected t K ω) (ht : 0 < t) (hk : 0 < K) (hd : K = 2*t*d)
    (hx : Fits P false k j) (hz : Fits Q true k j) :
    Earned j (kernel k ω) (offset k t K ω / Instrument.weight k t K)
      (slope k t K ω / Instrument.weight k t K) (valueAt P false d ω + valueAt Q true d ω) := by
  have hj (q : Bool) : 0 < Instrument.weight q t K := by
    cases q <;> simp only [Instrument.weight,ite_true,Bool.false_eq_true,ite_false] <;> positivity
  obtain ⟨l,φ,hl,hw,hg⟩ := h.realizes
  refine ⟨l,_,_,_,_,fun i => structureFactor k (φ i),hl,
    (kernel_cont k).continuousAt.tendsto.comp hw,
    ((offset_cont k t K).continuousAt.tendsto.comp hw).div_const _,
    ((slope_cont k t K).continuousAt.tendsto.comp hw).div_const _,
    (score_limit hx hl hw d).add (score_limit hz hl hw d),?_⟩
  filter_upwards [hl.eventually separate] with i hi
  obtain ⟨he,hv,m,hm⟩ := hg i
  exact ⟨result he ht hk.le hv hm k (hj k),
    (add_le_add (score hx he ht hk.le (hj false) hv hm hi hd)
      (score hz he ht hk.le (hj true) hv hm hi hd)).trans_eq (two_sums ..)⟩

def net (P Q : Trial) (d : ℝ) (ω : State) :=
  valueAt P false d ω + valueAt Q true d ω

theorem x_bound (h : Selected t K ω) (ht : 0 < t) (hk : 0 < K) (hd : K = 2*t*d)
    (hx : Fits P false false j) (hz : Fits Q true false j) (hj : 1 ≤ j) (hr : 0 < r)
    (ha : 0 ≤ Cx ω + d*Cz ω) (hb : 0 ≤ Cz ω + d*Cx ω)
    (hf : ∀ n, fee j n ≤ a) (hg : ∀ n, fee (j+1) n ≤ b) :
    net P Q d ω - ((r^2+(Cx ω + d*Cz ω))*a + (Cz ω + d*Cx ω)*b)/(4*r)
      ≤ condensate ω / 2 := by
  have he := match_scores h ht hk hd hx hz
  rw [offset_eq hd,slope_eq hd] at he
  change Earned j _ (2*t*_/ (2*t)) (2*t*_/ (2*t)) _ at he
  rw [mul_div_cancel_left₀ _ (by positivity : 2*t ≠ 0),mul_div_cancel_left₀ _ (by positivity :
    2*t ≠ 0)] at he
  have hw := h.min ht
  rw [← x_weight hw.1 h.symm (half_rho ht hk.le hw)]
  exact infrared he hj hr ha hb hf hg

theorem z_bound (h : Selected t K ω) (ht : 0 < t) (hk : 0 < K) (hd : K = 2*t*d)
    (hx : Fits P false true j) (hz : Fits Q true true j) (hj : 1 ≤ j) (hr : 0 < r)
    (ha : 0 ≤ 2*Cx ω/d) (hf : ∀ n, fee j n ≤ a) (hg : ∀ n, fee (j+1) n ≤ b) :
    net P Q d ω - ((r^2+2*Cx ω/d)*a + (2*Cx ω/d)*b)/(4*r) ≤ bz ω := by
  have he := match_scores h ht hk hd hx hz
  have hw : 4*t*Cx ω / K = 2*Cx ω/d := by
    have hp : 0 < d := pos_of_mul_pos_right (hd ▸ hk : 0 < 2*t*d) (by positivity)
    rw [hd]
    field_simp
    ring
  change Earned j _ (4*t*Cx ω / K) (4*t*Cx ω / K) _ at he
  rw [hw] at he
  rw [← checker_weight (h.min ht).1]
  exact infrared he hj hr ha ha hf hg

end XY.Square.Momentum.Spectrum
