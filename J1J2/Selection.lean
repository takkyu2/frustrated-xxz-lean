module

public import J1J2.TiltLimit

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

open Neel
variable {ω u v : State} {g K t D a b : ℝ}

variable {ε e : ℝ}

theorem left_compare (h : Ground (1/2) K g ω) (hk : K < 1) : leftRate g ≤ zRate g ω := by
  obtain ⟨v,_,hv,_,he,_⟩ := rate_range g
  rw [he]
  have hs := right_sandwich h hv hk
  exact hs.1.trans hs.2

theorem right_compare (h : Ground (1/2) K g ω) (hk : 1 < K) : zRate g ω ≤ rightRate g := by
  obtain ⟨_,v,_,hv,_,he,_⟩ := rate_range g
  rw [he]
  have hs := right_sandwich hv h hk
  exact hs.1.trans hs.2

theorem Calibrated.bounds (h : Calibrated D e g ω) (hD : 0 < D) (hw : TI ω) :
    rightRate 0 - e < zRate g ω ∧ zRate g ω < leftRate 0 + e := by
  have hx := mul_nonneg hD.le (add_nonneg (bX_pos hw) (bY_pos hw))
  have hz := mul_nonneg hD.le (bZ_pos hw)
  constructor <;> linarith only [hx,hz,abs_lt.mp h.1,abs_lt.mp h.2]

theorem rate_bounds (hg : 0 ≤ g) (hu : g < 1/2) (hD : 0 < D)
    (h : ∀ v, Ground (1/2) 1 g v → Calibrated D e g v) :
    |leftRate g - leftRate 0| < e ∧ |rightRate g - rightRate 0| < e := by
  obtain ⟨p,q,hp,hq,hl,hr,he⟩ := rate_range g
  obtain ⟨u,v,h₁,h₂,hz,_,hx,hy,_⟩ := two_axes hg hu
  have ha := abs_lt.mp (h u h₁).1
  have hb := abs_lt.mp (h v h₂).2
  rw [hz,mul_zero] at ha
  rw [hx,hy,zero_add,mul_zero] at hb
  rw [abs_lt,abs_lt]
  exact ⟨⟨by linarith only [ha,(he _ h₁).2],by linarith only [hl,((h _ hp).bounds hD hp.1).2]⟩,
    ⟨by linarith only [hr,((h _ hq).bounds hD hq.1).1],by linarith only [hb,(he _ h₂).1]⟩⟩

theorem Calibration.near (hD : Calibration D) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      |leftRate g - leftRate 0| < ε ∧ |rightRate g - rightRate 0| < ε ∧
      |jump g - jump 0| < ε ∧
      ∀ K, |K-1| ≤ c → ∀ ω, Ground (1/2) K g ω →
        |totalBragg ω-radiusSq| < ε ∧
        (K < 1 → |bX ω+bY ω-radiusSq| < ε ∧ bZ ω < ε ∧ |zRate g ω-leftRate 0| < ε) ∧
        (1 < K → |bZ ω-radiusSq| < ε ∧ bX ω+bY ω < ε ∧ |zRate g ω-rightRate 0| < ε) := by
  let r := min (ε/3) (D*ε/3)
  have hd := hD.pos
  have hr : 0 < r := by unfold r; positivity
  have he : 2*r < ε := by linarith only [hε,show r ≤ ε/3 from min_le_left _ _]
  have he' : 2*r < D*ε := by
    linarith only [mul_pos hd hε,show r ≤ D*ε/3 from min_le_right _ _]
  obtain ⟨c,hc,hc',h⟩ := hD.stable hr
  refine ⟨c,hc,hc',fun g hg hg' => ?_⟩
  have ht := rate_bounds hg (by linarith) hd (h g hg hg' 1 (by simp; exact hc.le))
  have hL := abs_lt.mp ht.1
  have hR := abs_lt.mp ht.2
  refine ⟨ht.1.trans (by linarith),ht.2.trans (by linarith),?_,fun K hK ω hw => ?_⟩
  · change |leftRate g - rightRate g - (leftRate 0 - rightRate 0)| < _
    rw [abs_lt]
    constructor <;> linarith only [hL,hR,he]
  have hf := h g hg hg' K hK ω hw
  have hl := abs_lt.mp hf.1
  have hu := abs_lt.mp hf.2
  have hj : leftRate 0 - rightRate 0 = D*radiusSq := hD.jump_eq
  have hv := hf.bounds hd hw.1
  refine ⟨?_,fun hk => ?_,fun hk => ?_⟩
  · unfold totalBragg
    rw [abs_lt]
    constructor <;> apply lt_of_mul_lt_mul_left _ hd.le <;> linarith only [hl,hu,hj,he']
  · have hm := left_compare hw hk
    refine ⟨?_,?_,?_⟩
    · rw [abs_lt]
      constructor <;> apply lt_of_mul_lt_mul_left _ hd.le <;>
        linarith only [hu,hj,he',hv.2,hL,hm]
    · apply lt_of_mul_lt_mul_left _ hd.le
      linarith only [hl,he',hL,hm]
    · rw [abs_lt]
      constructor <;> linarith only [hv.2,hL,he,hr,hm]
  · have hm := right_compare hw hk
    refine ⟨?_,?_,?_⟩
    · rw [abs_lt]
      constructor <;> apply lt_of_mul_lt_mul_left _ hd.le <;>
        linarith only [hl,hj,he',hv.1,hR,hm]
    · apply lt_of_mul_lt_mul_left _ hd.le
      linarith only [hu,he',hR,hm]
    · rw [abs_lt]
      constructor <;> linarith only [hv.1,hR,he,hr,hm]

end FrustratedXXZ
