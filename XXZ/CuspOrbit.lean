module

public import XXZ.CuspPrice

/-!
# The anisotropy derivative on an extremal periodic minimizer
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset CellOrder Neel Pulse.Axis

variable {t K μ a b p q : ℝ} {L : ℕ} {ω η ξ : State}
  {x y : Cell} {z : ℂ}

def bonus (η : State) := ∑ e, (η [(0,false),(step e,false)]).re

theorem bonus_pos (ht : 0 < t) (he : Top t η)
    (hm : 0 < M t (2*t) (2*(2*t))) : 0 < bonus η :=
  sum_pos (fun b _ => strict ht he hm b) univ_nonempty

def floorZ (η : State) := centeredZ η - bonus η

theorem post (ht : 0 < t) (he : Top t η) (hs : a^2+b^2=1) (hz : ‖z‖ = 1) :
    centeredZ (cellMean 1 (ray η a b z)) = floorZ η + Neel.cosine a b ^ 2 * bonus η := by
  have hw := (orbit_eq ht (by decide : Even (1+3)) he (ω:=ray η a b z)).mpr
    (mem_orbit.mpr ⟨a,b,z,hs,hz,rfl⟩)
  have hf (x) : (corr η x x).re = rho η := diag_pair he.1.1 x
  have hg (x) : (corr (cellMean 1 (ray η a b z)) x x).re = rho (cellMean 1 (ray η a b z)) :=
    diag_pair hw.min.2.1 x
  have hv (e) := rate ht he hs hz e
  simp only [longitudinalBond,hf,hg] at hv
  rw [show Neel.cosine a b ^ 2 = 1 - Neel.sine a b ^ 2 from eq_sub_of_add_eq (turn_unit_circle hs)]
  simp only [floorZ,centeredZ,pairs,bonus,Fintype.sum_bool]
  linear_combination (hv true + hv false)/4

theorem realized (ht : 0 < t) (he : Top t η) :
    ∃ ω, Minimizes t (2*t) (2*(2*t)) ω ∧ centeredZ ω = floorZ η := by
  obtain ⟨a,b,hs,hc,_⟩ := choose_angle (c:=0) (d:=1) (by norm_num)
  have hw : Point t 1 (ray η a b 1) := (orbit_eq ht (by decide) he).mpr
    (mem_orbit.mpr ⟨a,b,1,hs,norm_one,rfl⟩)
  exact ⟨_,hw.min.2,by simpa [hc] using post ht he hs (norm_one (α:=ℂ))⟩

end XY.Square.Cusp
