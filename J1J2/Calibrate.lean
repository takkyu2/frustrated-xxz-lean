module

public import J1J2.OrbitSum

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

open Neel
variable {ω u v : State} {g K t D a b : ℝ}

def leftRate (g : ℝ) := derivWithin (energyDensity g) (Set.Iic 1) 1
def rightRate (g : ℝ) := derivWithin (energyDensity g) (Set.Ici 1) 1

theorem rate_range (g : ℝ) :
    ∃ u v, Ground (1/2) 1 g u ∧ Ground (1/2) 1 g v ∧
      leftRate g = zRate g u ∧ rightRate g = zRate g v ∧
      ∀ ω, Ground (1/2) 1 g ω → rightRate g ≤ zRate g ω ∧ zRate g ω ≤ leftRate g := by
  obtain ⟨u,v,hu,hv,h,hl,hr⟩ := envelope g 1
  unfold leftRate rightRate
  rw [hl.derivWithin (uniqueDiffWithinAt_Iic _),hr.derivWithin (uniqueDiffWithinAt_Ici _)]
  exact ⟨u,v,hu,hv,rfl,rfl,h⟩

/-- The two affine laws hold on the whole isotropic face at g = 0.
Both endpoints are realized by aligned states. -/
structure Calibration (D : ℝ) : Prop where
  pos : 0 < D
  plane : ∀ ω, Ground (1/2) 1 0 ω → zRate 0 ω + D*bZ ω = leftRate 0
  axis : ∀ ω, Ground (1/2) 1 0 ω → zRate 0 ω - D*(bX ω + bY ω) = rightRate 0

theorem calibration (hr : 0 < radiusSq) : ∃ D, Calibration D := by
  obtain ⟨D,hd,he⟩ := gap_source hr
  have h (w) (hw : Ground (1/2) 1 0 w) := he w hw
  have ht (w) (hw : Ground (1/2) 1 0 w) :
      3*zRate 0 w - energyDensity 0 1 = D * (radiusSq - 3*bZ w) := by
    rw [← hw.value]
    exact h w hw
  obtain ⟨u,v,hu,hv,hz,_,hx,hy,_⟩ := two_axes le_rfl (by norm_num : (0:ℝ)<1/2)
  obtain ⟨p,q,hp,hq,hl,hr',hc⟩ := rate_range 0
  have ha (w) (hw : Ground (1/2) 1 0 w) :
      zRate 0 w + D*bZ w = zRate 0 u := by
    have he' := ht _ hu
    rw [hz] at he'
    linarith only [ht _ hw,he']
  have hb (w) (hw : Ground (1/2) 1 0 w) :
      zRate 0 w - D*(bX w + bY w) = zRate 0 v := by
    have he' := isotropic_sum hv
    rw [hx,hy,zero_add,zero_add] at he'
    linarith only [ha _ hw,ha _ hv,congrArg (D * ·) (isotropic_sum hw),congrArg (D * ·) he']
  have hl' : zRate 0 u = leftRate 0 := by
    linarith only [hl,(hc _ hu).2,ha _ hp,mul_nonneg hd.le (bZ_pos hp.1)]
  have hr'' : zRate 0 v = rightRate 0 := by
    linarith only [hr',(hc _ hv).1,hb _ hq,mul_nonneg hd.le (add_nonneg (bX_pos hq.1) (bY_pos hq.1))]
  exact ⟨D,hd,fun w hw => (ha w hw).trans hl',fun w hw => (hb w hw).trans hr''⟩

theorem Calibration.jump_eq (h : Calibration D) : jump 0 = D*radiusSq := by
  obtain ⟨ω,hw⟩ := physical_exists (1/2) 1 0
  change leftRate 0 - rightRate 0 = _
  rw [← h.plane ω hw,← h.axis ω hw,← isotropic_sum hw]
  ring

theorem jump_pos (hr : 0 < radiusSq) : 0 < jump 0 := by
  obtain ⟨D,h⟩ := calibration hr
  rw [h.jump_eq]
  exact mul_pos h.pos hr

end FrustratedXXZ
