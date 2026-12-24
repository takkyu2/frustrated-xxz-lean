module

public import J1J2.PlaneTest

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {L n : ℕ} {K g : ℝ} {ω : State} {p : Site L}

/-- First explicit continuous easy-plane subregion certified by finite-cluster bounds. -/
def arc (K : ℝ) := 0.068 - 0.251*K + 0.067*K^2

namespace Arc

def c (K : ℝ) := 0.12477 + 0.005*K
def d (K : ℝ) := 1143/3200 - 2*c K
def s (K : ℝ) := 0.081 + 0.08*K
def r (K : ℝ) := 0.51 + 0.02*K

theorem range (hk : 0 ≤ K) (hu : K ≤ 293/1000) : 1/5000 ≤ arc K ∧ arc K ≤ 0.068 := by
  unfold arc
  constructor
  · linarith only [sq_nonneg (K-0.293),hu]
  · linarith only [hk,mul_le_mul_of_nonneg_left hu hk]

set_option maxHeartbeats 1200000 in
theorem trial (hk : 0 ≤ K) (hu : K ≤ 293/1000) :
    (1-2*arc K)*(2*c K + K*d K) ≤
      Bath.formula K 1 1 (s K)/2 - arc K*(0.8036+0.1964*K) := by
  rw [le_sub_iff_add_le, Bath.formula,le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  unfold d c s arc
  have ha : 0 ≤ 0.3-K := by linarith
  linarith only [hk,mul_nonneg hk (sq_nonneg (K-0.4)),pow_nonneg hk 3,pow_nonneg hk 5,
    mul_nonneg (pow_nonneg hk 3) ha,mul_nonneg (pow_nonneg hk 5) ha]

theorem floor (hk : 0 ≤ K) (hu : K ≤ 293/1000) (hg : 0 ≤ g) (hl : g ≤ arc K)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) : c K ≤ cNN ω := by
  have he := bath_lower hk (by linarith) hg hw hb
    (show 0 < s K by unfold s; positivity)
    (show 3*s K^2 < 1 by unfold s; nlinarith)
  have hp : 2*(2*c K+K*d K) ≤ 0.8036+0.1964*K := by
    unfold d c
    nlinarith
  have h1 := (range hk hu).2
  have h2 : 0 < 1-2*g := by linarith
  have h3 : 2*c K + K*d K ≤ 2*cNN ω + K*dNN ω := by
    apply le_of_mul_le_mul_left _ h2
    linarith only [trial hk hu,he,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hp)]
  unfold d at h3
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 2-2*K)
  linarith only [h3,mul_le_mul_of_nonneg_left (cluster_ti hw.1) hk]

set_option maxHeartbeats 800000 in
theorem price (hk : 0 ≤ K) (hu : K ≤ 293/1000) :
    0.489*capA K (arc K) (c K) (d K) 0.2505 + 0.373*capB K (c K) (d K) ≤
      (1-2*arc K)*(4*r K*(c K-1/5000)-0.489*r K^2) := by
  unfold capA capB d c r arc
  have ha : 0 ≤ 0.18-(K-0.122) := by linarith
  have hb : 0 ≤ 0.18^2-(K-0.122)^2 := by nlinarith
  have hc := sq_nonneg (K-0.122)
  linarith only [hk,hc,mul_nonneg hc ha,mul_nonneg hc hb]

theorem atom (hk : 0 ≤ K) (hu : K ≤ 293/1000) (hg : 0 ≤ g) (hl : g ≤ arc K)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) :
    1/5000 ≤ bx ω := by
  have hm := (range hk hu).2
  have hc := floor hk hu hg hl hw hb
  have hd : dNN ω ≤ d K := by unfold d; linarith only [hc,cluster_ti hw.1]
  refine plane_test hk (by linarith) hg (by linarith) hw hb hc hd (by unfold c; positivity)
    (by unfold d c; linarith) (by norm_num : (1:ℝ)/4 ≤ 0.2505) (by unfold c; linarith)
    (by unfold r; positivity : 0 < r K) ?_ ?_
  · unfold r
    nlinarith [mul_nonneg hk (show 0 ≤ 0.068-g by linarith)]
  have hp : 0 ≤ 4*r K*(c K-1/5000)-0.489*r K^2 := by
    unfold r c
    nlinarith
  refine le_trans ?_ ((price hk hu).trans (mul_le_mul_of_nonneg_right (by linarith) hp))
  unfold capA
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+K by positivity)]

end Arc

theorem easy_plane (hk : 0 ≤ K) (hu : K ≤ 293/1000) (hg : 0 ≤ g) (hl : g ≤ arc K)
    (hw : Ground (1/2) K g ω) : 2*(1/5000) ≤ bX ω + bY ω := by
  obtain ⟨ξ,hξ,hb,he⟩ := twirl_physical hw
  rw [← he]
  exact mul_le_mul_of_nonneg_left (Arc.atom hk hu hg hl hξ hb) (by norm_num)

end FrustratedXXZ
