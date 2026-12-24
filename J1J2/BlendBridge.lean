module

public import J1J2.BlendCurve
public import J1J2.TorusCompact
public import J1J2.MosaicNeutral

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Blend

variable {I : Type} [Fintype I] {K g c d e f : ℝ} {ω : State}


namespace Edge

variable {a b p : Edge} {t : ℝ}

/-- A horizontal connection is only needed above the region proved
by the smaller cluster estimate. -/
def lowOK (a b : Edge) :=
  (a.lo = 0 ∧ b.lo = 0) ∨
  (b.coord ≤ 0.6 ∧ a.lo ≤ lowerCurve a.coord ∧ b.lo ≤ lowerCurve b.coord)

theorem mix_curve (ht : 0 ≤ t) (hu : t ≤ 1) (x y : ℝ) :
    mix t (lowerCurve x) (lowerCurve y) ≤ lowerCurve (mix t x y) := by
  have hd : 0 ≤ 0.070 * t * (1-t) * ((x-y)/0.63)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht) (sub_nonneg.mpr hu)) (sq_nonneg _)
  apply sub_nonneg.mp
  refine hd.trans_eq ?_
  unfold mix lowerCurve Crown.frontier Crown.ceiling
  ring

theorem mix_le {x y z v : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (ha : x ≤ z) (hb : y ≤ v) :
    mix t x y ≤ mix t z v :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu)) (mul_le_mul_of_nonneg_left hb ht)

def Bridge (a b : Edge) :=
  ∀ {K g : ℝ} {ω : State}, a.coord ≤ K → K ≤ b.coord →
    0 ≤ K → K ≤ 19/25 → 0 ≤ g → g ≤ frontier K →
    Ground (1/2) K g ω → 2*(1/5000) ≤ bX ω+bY ω

theorem Bridge.join (h : a.Bridge b) (h' : b.Bridge p) : a.Bridge p := by
  intro K g ω hl hr hk hu hg hv hw
  rcases le_total K b.coord with hb|hb
  · exact h hl hb hk hu hg hv hw
  exact h' hb hr hk hu hg hv hw

def Roof (a b : Edge) := ∃ u v : ℝ, a.hi = u - v*a.coord ∧ b.hi = u - v*b.coord ∧
    ∀ x, frontier x ≤ u-v*x

theorem Roof.upper (h : a.Roof b) (he : mix t a.coord b.coord = K)
    (hg : g ≤ frontier K) : g ≤ mix t a.hi b.hi := by
  obtain ⟨u,v,ha,hb,hp⟩ := h
  rw [ha,hb]
  refine (hg.trans (hp K)).trans_eq ?_
  rw [← he,mix,mix]
  ring

theorem connect (ha : a.valid (1/5000)) (hb : b.valid (1/5000))
    (hc : Verified (cells (a.box b))) (hd : lowOK a b) (hf : a.Roof b) :
    a.Bridge b := by
  intro K g ω hl hr hk hu hg hv hw
  obtain ⟨t,ht,ht',hex⟩ := segment hl hr
  by_cases hz : mix t a.lo b.lo ≤ g
  · obtain ⟨ξ,hξ,hbal,hs,he⟩ := Mosaic.physical hw
    rw [← he]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    exact bound ha hb hc ht ht' hex hz (hf.upper hex hv) hk (by linarith only [hu]) hg
      ((Blend.range hk hv).trans (by norm_num)) hξ hbal hs
  rcases hd with h|⟨hc',ha',hb'⟩
  · simp [h.1,h.2,mix,hg] at hz
  apply band_order hk (hr.trans (hc'.trans (by norm_num))) hg _ hw
  rw [← hex]
  exact (le_of_not_ge hz).trans ((mix_le ht ht' ha' hb').trans (mix_curve ht ht' _ _))

end Edge

end Blend
end FrustratedXXZ
