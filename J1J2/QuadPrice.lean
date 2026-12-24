module

public import J1J2.QuadControls

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Quad

open TorusFee

variable {ω : State} {c d e f K g r X Y Z x : ℝ}

theorem Walls.price (h : Walls c d e f) (hk : 0 ≤ K) (hu : K ≤ 0.365) (hg : 0 ≤ g)
    (hl : g ≤ threshold K) (ht : 0 ≤ excess K g c d e f) :
    cost K g c d e f + (gauge (K/0.365))^2*(0.538-0.032*g)/(1-2*g) ≤
    4*gauge (K/0.365)*((1/4+2*c+e)/4-1/5000) := by
  let x := K/0.365
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := (div_le_one (by norm_num)).mpr hu
  have hi : 0 ≤ 1-x := sub_nonneg.mpr hx'
  have hc : 0 < 1-2*g := by unfold threshold at hl; linarith only [hl,show 0 ≤ K/0.365 by positivity]
  have hP : 0 ≤ payment x := by unfold payment; positivity
  have hz : ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ g = z*ceiling x := by
    change g ≤ ceiling x at hl
    rcases (hg.trans hl).eq_or_lt with he|he
    · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
    exact ⟨g/ceiling x,div_nonneg hg he.le,(div_le_one he).mpr hl,
      (div_mul_cancel₀ g he.ne').symm⟩
  obtain ⟨z,hz,hz',he⟩ := hz
  have ha := quadratic hz hz' (evaluation h.base hx hx')
    (evaluation h.mid hx hx') (evaluation h.high hx hx')
  have hid : curve c d e f z (z^2) x =
      (1-2*g)*(4*gauge x*((1/4+2*c+e)/4-1/5000)-cost K g c d e f) -
        (gauge x)^2*(0.538-0.032*g)-payment x*excess K g c d e f := by
    have hK : 0.365*x=K := by unfold x; ring
    unfold curve freePart gain cost
    rw [hK,he]
    ring
  rw [hid] at ha
  rw [← le_sub_iff_add_le',div_le_iff₀ hc]
  unfold x at hP ha
  linarith only [ha,mul_nonneg hP ht]

theorem Walls.atom (hk : 0 ≤ K) (hu : K ≤ 0.365) (hg : 0 ≤ g) (hl : g ≤ threshold K)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω)
    (h : Walls (cNN ω) (dNN ω) (cDiag ω) (dDiag ω)) : 1/5000 ≤ bx ω := by
  have h1 : g ≤ 0.155 := by unfold threshold at hl; linarith only [hl,show 0 ≤ K/0.365 by positivity]
  have hr : 0 < gauge (K/0.365) := by unfold gauge; positivity
  have ht := excess_nonneg hw hk hg
  refine square_order hk hg (by linarith) hr hw hb fun X Y Z hm => ?_
  exact (h.cap.bill hk hu hg h1 ht hm _).trans (h.price hk hu hg hl ht)

end Quad
end FrustratedXXZ
