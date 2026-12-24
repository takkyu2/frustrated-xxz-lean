module

public import XXZ.CuspQuarter

/-!
# Reduction to the two diagonal components of the bond tensor
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset CellOrder Neel Pulse.Axis

variable {t K μ a b p q : ℝ} {L : ℕ} {ω η ξ : State}
  {x y : Cell} {z : ℂ}

theorem double_turn (hw : Local ω) (hs : a^2+b^2=1) (hp : p^2+q^2=1)
    (hc : Neel.cosine p q=0) (hd : Neel.sine p q=1) (x y : Cell) :
    longitudinalBond (meridian a b ω) x y + longitudinalBond (meridian a (-b) ω) x y =
      2 * longitudinalBond ω x y + 2 * Neel.sine a b ^ 2 *
      (longitudinalBond (meridian p q ω) x y - longitudinalBond ω x y) := by
  let F : Finset Cell := {x,y}
  let i : F := ⟨x,by simp [F]⟩
  let j : F := ⟨y,by simp [F]⟩
  let f := inPatch F
  have hr (u v : ℝ) : spin u v (pull f (gauge ω)) = pull f (spin u v (gauge ω)) :=
    funext fun _ => (spin_relabel ..).symm
  have hv (ξ : State) (h : Local ξ) :
      zz (pull f ξ) i j = longitudinalBond ξ x y := read_zz (h _ f) i j
  have hg (ξ : State) : longitudinalBond (gauge ξ) x y = longitudinalBond ξ x y := by
    rw [longitudinalBond,gauge_joint,gauge_diag,gauge_diag]
    rfl
  have he := pair_tilt (m:=pull f (gauge ω)) (gauge_local hw _ f) hs hp hc hd i j
  have hs' : a^2+(-b)^2=1 := by simpa using hs
  rw [hr,hr,hr,hv _ (local_spin hs (gauge_local hw)),hv _ (local_spin hs' (gauge_local hw)),
    hv _ (local_spin hp (gauge_local hw)),hv _ (gauge_local hw),hg] at he
  simp only [meridian,hg]
  exact he

theorem averaged (ht : 0 < t) (he : Top t η) (hs : a^2+b^2=1) (hp : p^2+q^2=1)
    (hc : Neel.cosine p q=0) (hd : Neel.sine p q=1) (e : Bool) :
    longitudinalBond (cellMean 1 (meridian a b η)) 0 (step e) =
      longitudinalBond η 0 (step e) + Neel.sine a b ^ 2 *
      (longitudinalBond (cellMean 1 (meridian p q η)) 0 (step e) - longitudinalBond η 0 (step e)) := by
  let f (ω : State) := longitudinalBond (cellMean 1 ω) 0 (step e) - 1
  have hv : f (meridian a b η) + f (meridian a (-b) η) =
      2 * f η + 2 * Neel.sine a b ^ 2 * (f (meridian p q η) - f η) := by
    simp only [f,mean_longitudinal,block,smul_eq_mul,← mul_sum]
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    linear_combination ((volume 1)⁻¹) * double_turn he.1.1.1 hs hp hc hd (liftSite 1 i)
      (liftSite 1 i + step e)
  simp only [f,flip_tilt ht he hs,mean_of_ti he.1.1] at hv
  linarith only [hv]

end XY.Square.Cusp
