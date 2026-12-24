module

public import J1J2.ChessCorner

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.RotorBox Matrix Finset


namespace Trial

variable {L : ℕ} {x y : Site L} {a : Bool} {r : Rotor}

variable {U : Op (Site L)} {K g : ℝ} {ω : State}

theorem bare_read {φ : Wave (Site L)} (hm : mass φ = 1) (h : x ≠ y)
    {u v w : ℝ} (hr : Read φ x y u v w) (t K : ℝ) :
    Mirror.bare t K φ x y = (-2*t*(u-v)+K*w)/4 := by
  obtain ⟨ha,hb⟩ := hr.bonds h hm
  rw [Mirror.bare,Mirror.pair_eq hm,← pair_pure]
  linear_combination -(t/2)*ha + (K/4)*hb

theorem color_sum (ho : 2 ∣ L+3) (u v : ℝ) :
    ∑ x : Site L, (if shade ho x = 0 then u else v) = volume L * ((u+v)/2) := by
  let w (x : Site L) := if shade ho x = 0 then u else v
  let d := project L (step false)
  have he (x : Site L) : w x + w (x+d) = u+v := by
    have hs : shade ho (x+d) = shade ho x + 1 := shade_tip ho (x,false)
    unfold w
    rw [hs]
    by_cases hx : shade ho x = 0
    · simp [hx]
    have hh : shade ho x + 1 = 0 := (show ∀ z : ZMod 2, z ≠ 0 → z+1=0 by decide) _ hx
    simp [hx,hh,add_comm]
  have hh := Equiv.sum_comp (Equiv.addRight d) w
  simp only [Equiv.coe_addRight] at hh
  have ht : ∑ x, (w x+w (x+d)) = volume L * (u+v) := by
    simp only [he,sum_const,card_univ,nsmul_eq_mul,volume]
  rw [sum_add_distrib,hh] at ht
  change ∑ x, w x = _
  linarith only [ht]

def axialGain (K : ℝ) (r : Rotor) := (r.cos^6+(1+K)*r.sin*r.cos^3)/4

def diagonalLoss (K : ℝ) (r : Rotor) :=
  (sharedCos r+(1+K)*sharedSin r/2)/4

theorem box_trial (ho : 2 ∣ L+3) (h : Large L) (r : Rotor) (K g : ℝ) :
    boxMin (1/2) K g L ≤ -2*(axialGain K r - g*diagonalLoss K r) := by
  obtain ⟨U,hu⟩ := Tilt.exists_unit (Site L) (c:=0) (s:=1) le_rfl (by norm_num)
  let ψ := (chess ho).circuit.state r univ
  let φ := U *ᵥ ψ
  have hm : mass φ = 1 := (act_norm hu.unit ψ).trans ((chess ho).circuit.state_unit ..)
  have ha (x : Site L) (a) : Mirror.bare (1/2) K φ x (x+project L (step a)) =
      -axialGain K r := by
    rw [bare_read hm (neighbor_ne L x a) ((axial_read ho x a r).turn hu),axialGain]
    ring
  have hd (x : Site L) (a) : Mirror.bare (-(1/2)) K φ x (x+project L (diagStep a)) =
      if shade ho x = 0 then (sharedCos r + K*sharedSin r)/4
      else (sharedCos r + sharedSin r)/4 := by
    have he := diagonal_read ho h x a r
    dsimp only at he
    split <;> rename_i hx
    · rw [ite_eq_left hx] at he
      rw [bare_read hm (opposite_ne h x a) (he.turn hu)]
      ring
    rw [ite_eq_right hx] at he
    rw [bare_read hm (opposite_ne h x a) (he.turn hu)]
    ring
  apply le_of_mul_le_mul_right _ (volume_pos L)
  apply (box_lower hm (1/2) K g).trans_eq
  rw [finiteEnergy,← sum_diagonals]
  simp only [Mirror.total,ha,hd,color_sum ho,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_bool,Nat.cast_ofNat,volume,diagonalLoss]
  ring

def value (K g c s : ℝ) :=
  (c^6+(1+K)*s*c^3 - g*((c^4+s^4)*c^4 + (1+K)*c^6*s^2))/4

/-- Variational upper bound on the bulk energy density in physical units, accounting for the exact diagonal loss on both sublattices. -/
theorem pressure (K g : ℝ) {c s : ℝ} (hc : 0 ≤ c) (he : c^2+s^2 = 1) :
    bulkEnergy (1/2) K g ≤ -2*value K g c s := by
  obtain ⟨r,hr,hs⟩ := rotor_exists hc he
  have hl : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  apply le_of_tendsto ((thermodynamic (1/2) K g).comp hl)
  filter_upwards [hl.eventually large_limit] with n h
  apply (box_trial (by omega : 2 ∣ 2*n+1+3) h r K g).trans_eq
  rw [axialGain,diagonalLoss,sharedCos,sharedSin,hr,hs,value]
  ring

theorem local_lower (hw : Minimizer (1/2) K g ω) {c s : ℝ} (hc : 0 ≤ c)
    (he : c^2+s^2 = 1) :
    value K g c s ≤ 2*cNN ω + K*dNN ω - g*(2*cDiag ω + K*dDiag ω) := by
  have hm := pressure K g hc he
  rw [← hw.value,corr_density] at hm
  linarith only [hm]

end Trial
end FrustratedXXZ
