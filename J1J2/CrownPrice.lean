module

public import J1J2.CrownControls
public import J1J2.SeamPrice

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Crown

open TorusFee TorusFee.Moment

variable {ω : State} {K g r c d e f x y Q : ℝ}

theorem Walls.price (h : Walls c d e f Q) (hk : 0 ≤ K) (hu : K ≤ 0.63) (hg : 0 ≤ g)
    (hl : g ≤ frontier K) (ht : 0 ≤ excess K g c d e f) (ht2 : 0 ≤ excess2 K g c d e f) :
    net K g c d e f + (gauge (K/0.63))^2*premium g/(1-2*g) ≤
    4*gauge (K/0.63)*(0.021484375+0.1953125*c+0.1796875*e+Q-1/5000) := by
  let x := K/0.63
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := (div_le_one (by norm_num)).mpr hu
  have hi : 0 ≤ 1-x := sub_nonneg.mpr hx'
  have hc : 0 < 1-2*g := by linarith only [hl,frontier_le hk]
  have hP : 0 ≤ payment x := by unfold payment; positivity
  have hP2 : 0 ≤ payment2 x := by unfold payment2; positivity
  have hz : ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ g = z*ceiling x := by
    change g ≤ ceiling x at hl
    rcases (hg.trans hl).eq_or_lt with he|he
    · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
    exact ⟨g/ceiling x,div_nonneg hg he.le,(div_le_one he).mpr hl,
      (div_mul_cancel₀ g he.ne').symm⟩
  obtain ⟨z,hz,hz',he⟩ := hz
  have ha := quadratic hz hz' (h.base hx hx')
    (h.mid hx hx') (h.high hx hx')
  have hid : curve c d e f Q z (z^2) x =
      (1-2*g)*(4*gauge x*(0.021484375+0.1953125*c+0.1796875*e+Q-1/5000)-net K g c d e f) -
        (gauge x)^2*premium g-payment x*excess K g c d e f - payment2 x*excess2 K g c d e f := by
    have hK : 0.63*x=K := by unfold x; ring
    unfold curve freePart gain net premium
    rw [hK,he]
    ring
  rw [hid] at ha
  rw [← le_sub_iff_add_le',div_le_iff₀ hc]
  unfold x at hP hP2 ha
  linarith only [ha,mul_nonneg hP ht,mul_nonneg hP2 ht2]

theorem Walls.atom (hk : 0 ≤ K) (hu : K ≤ 0.63) (hg : 0 ≤ g) (hl : g ≤ frontier K)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω)
    (h : Walls (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) (distant (transverseKernel ω))) :
    1/5000 ≤ bx ω := by
  have h1 : g < 1/2 := by linarith only [hl,frontier_le hk]
  have hr : 0 < gauge (K/0.63) := by unfold gauge; positivity
  have ht : 0 ≤ excess K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) :=
    by
      unfold excess
      apply sub_nonneg.mpr
      have h' := Seam.SampleXY.lower hw hk hg
      norm_num [Seam.cost, Seam.SampleXY.price, Seam.Terms.atPoint] at h'
      unfold anchor
      linarith only [h']
  have ht2 : 0 ≤ excess2 K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) :=
    by
      unfold excess2
      apply sub_nonneg.mpr
      have h' := Seam.SampleHigh.lower hw hk hg
      norm_num [Seam.cost, Seam.SampleHigh.price, Seam.Terms.atPoint] at h'
      unfold ridge
      linarith only [h']
  refine totals.order hk hg h1 hr hw hb weight (limit hw.1) ?_
  rw [physical hw.1 hb]
  exact (cost_bound h.cap hk (by linarith only [hu]) hg h1 _).trans (h.price hk hu hg hl ht ht2)

end Crown
end FrustratedXXZ
