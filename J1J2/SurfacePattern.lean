module

public import J1J2.SurfaceFollow

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace Surface

variable {L : ℕ} {t K g : ℝ} {ω : State} {ψ : Wave (Site L)}

open TorusWindow

variable {N : ℕ → ℕ} {G D Y : ℕ → ℝ} {φ : ∀ n, Wave (Site (N n))} {a : Bool}

def signal (ψ : Wave (Site L)) : ℝ × ℝ × ℝ := (magnet false ψ, magnetY ψ, magnet true ψ)
def pattern (a : Bool) : ℝ × ℝ × ℝ :=
  if a then (0,0,radiusSq) else (radiusSq/2,radiusSq/2,0)

theorem forced (h : Ground (1/2) 1 0 ω) (hxy : bX ω = bY ω)
    (hz : 0 < radiusSq → zRate 0 ω = extreme a 0) : (bX ω,bY ω,bZ ω) = pattern a := by
  have ht := isotropic_sum h
  by_cases hr : 0 < radiusSq
  · obtain ⟨r,hr'⟩ := calibration hr
    specialize hz hr
    cases a
    · change zRate 0 ω = leftRate 0 at hz
      have hh : r*bZ ω = 0 := by linarith only [hz,hr'.plane _ h]
      have hv := (mul_eq_zero.mp hh).resolve_left hr'.pos.ne'
      simp only [pattern,Bool.false_eq_true,ite_false,Prod.mk.injEq]
      exact ⟨by linarith only [ht,hxy,hv],by linarith only [ht,hxy,hv],hv⟩
    · change zRate 0 ω = rightRate 0 at hz
      have hh : r*(bX ω + bY ω) = 0 := by linarith only [hz,hr'.axis _ h]
      have hv := (mul_eq_zero.mp hh).resolve_left hr'.pos.ne'
      simp only [pattern,ite_true,Prod.mk.injEq]
      exact ⟨by linarith only [hxy,hv],by linarith only [hxy,hv],by linarith only [ht,hv]⟩
  cases a <;> simp only [pattern,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] <;>
    refine ⟨?_,?_,?_⟩ <;> linarith only [ht,hr,bX_pos h.1,bY_pos h.1,bZ_pos h.1]

theorem symmetric (h : Ground (1/2) 1 0 ω) (hxy : bX ω = bY ω)
    (hz : zRate 0 ω = physical (1/2) 1 0 ω / 3) :
    (bX ω,bY ω,bZ ω) = (radiusSq/3,radiusSq/3,radiusSq/3) := by
  have ht := isotropic_sum h
  have hv : radiusSq - 3*bZ ω = 0 := by
    by_cases hr : 0 < radiusSq
    · obtain ⟨r,hr',he⟩ := gap_source hr
      apply (mul_eq_zero.mp (show r*(radiusSq - 3*bZ ω) = 0 by
        rw [← he _ h]; linarith only [hz])).resolve_left hr'.ne'
    linarith only [ht,hr,bX_pos h.1,bY_pos h.1,bZ_pos h.1]
  simp only [Prod.mk.injEq]
  exact ⟨by linarith only [ht,hxy,hv],by linarith only [ht,hxy,hv],by linarith only [hv]⟩

theorem signal_limit (b : Boxes N φ (fun _ => 1/2) Y G)
    (hw : converges φ ω) (hy : Tendsto Y atTop (𝓝 1)) (hg : Tendsto G atTop (𝓝 0)) :
    Tendsto (fun n => signal (φ n)) atTop (𝓝 (bX ω,bY ω,bZ ω)) := by
  obtain ⟨hx,ht,hz⟩ := b.components hw tendsto_const_nhds hy hg (by norm_num) (by norm_num)
  exact hx.prodMk_nhds (ht.prodMk_nhds (hz zero_lt_one))

theorem equal_xy (b : Boxes N φ (fun _ => 1/2) Y G) (hw : converges φ ω) : bX ω = bY ω := by
  change bX ω = bX (XY.phase Complex.I ω)
  rw [b.rotation hw]

end Surface
end FrustratedXXZ
