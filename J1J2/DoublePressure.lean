module

public import J1J2.DoublePanel
public import J1J2.DoubleCosts

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Trial.Double

open XY XY.Square XY.Square.RotorBox Matrix Finset

variable {L : ℕ} {p q : Ratio} {r s : Rotor} {z : Estimates} {ω : State} {K g : ℝ}

def value (z : Estimates) (K g : ℝ) :=
  -((charge z.north K (1/2) + charge z.south K (1/2)) +
    g*(charge z.even K (-(1/2)) + charge z.odd K (-(1/2))))/2

def play (ho : 2 ∣ L+3) (r s : Rotor) :=
  state (reverse (chess ho)) (chess ho) r s

theorem Invoice.finite (hz : Invoice p q z) (hp : p.Valid r) (hq : q.Valid s)
    (ho : 2 ∣ L+3) (h : Fits L) (K g : ℝ) :
    boxMin (1/2) K g L ≤ -2*value z K g := by
  obtain ⟨U,hu⟩ := Tilt.exists_unit (Site L) (c:=0) (s:=1) le_rfl (by norm_num)
  let φ := U *ᵥ play ho r s
  have hm : mass φ = 1 := (act_norm hu.unit _).trans (state_unit ..)
  have ha (x : Site L) (a) : Mirror.bare (1/2) K φ x (x+project L (step a)) =
      if shade ho x = 0 then charge z.north K (1/2) else charge z.south K (1/2) := by
    split <;> rename_i hx
    · have he := hz.north.bare (across_layout ho h x a hx) hp hq (by decide) hu K (1/2)
      rwa [at_zero,at_step] at he
    have he := hz.south.bare (returning_layout ho h x a hx) hp hq (by decide) hu K (1/2)
    rwa [at_zero,at_step] at he
  have hd (x : Site L) (a) : Mirror.bare (-(1/2)) K φ x (x+project L (diagStep a)) =
      if shade ho x = 0 then charge z.even K (-(1/2)) else charge z.odd K (-(1/2)) := by
    split <;> rename_i hx
    · have he := hz.even.bare (bright_layout ho h x a hx) hp hq (by decide) hu K (-(1/2))
      rwa [at_zero,at_diag] at he
    have he := hz.odd.bare (dark_layout ho h x a hx) hp hq (by decide) hu K (-(1/2))
    rwa [at_zero,at_diag] at he
  apply le_of_mul_le_mul_right _ (volume_pos L)
  apply (box_lower hm (1/2) K g).trans_eq
  rw [finiteEnergy,← sum_diagonals]
  simp only [Mirror.total,ha,hd,color_sum ho,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_bool,Nat.cast_ofNat,volume,value]
  ring

def Circle (p : Ratio) := 0 < p.d ∧ 0 ≤ p.c ∧ p.c^2+p.s^2 = (p.d:ℤ)^2

theorem Circle.rotor (h : Circle p) : ∃ r, p.Valid r := by
  obtain ⟨hd,hc,he⟩ := h
  have hD : 0 < (p.d:ℝ) := by exact_mod_cast hd
  have hE : (p.c:ℝ)^2+(p.s:ℝ)^2 = (p.d:ℝ)^2 := by exact_mod_cast he
  have hR : ((p.c:ℝ)/p.d)^2+((p.s:ℝ)/p.d)^2=1 := by
    rw [div_pow,div_pow,← add_div,hE,div_self (pow_ne_zero _ hD.ne')]
  obtain ⟨r,hr,hs⟩ := rotor_exists (by positivity) hR
  exact ⟨r,hd,by rw [hr,mul_div_cancel₀ _ hD.ne'],by rw [hs,mul_div_cancel₀ _ hD.ne']⟩

theorem Invoice.pressure (hz : Invoice p q z) (hp : Circle p) (hq : Circle q) (K g : ℝ) :
    bulkEnergy (1/2) K g ≤ -2*value z K g := by
  obtain ⟨r,hr⟩ := hp.rotor
  obtain ⟨s,hs⟩ := hq.rotor
  have hl : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  apply le_of_tendsto ((thermodynamic (1/2) K g).comp hl)
  filter_upwards [hl.eventually fits] with n h
  exact hz.finite hr hs (by omega : 2 ∣ 2*n+1+3) h K g

theorem Invoice.lower (hz : Invoice p q z) (hp : Circle p) (hq : Circle q)
    (hw : Minimizer (1/2) K g ω) :
    value z K g ≤ 2*cNN ω + K*dNN ω - g*(2*cDiag ω + K*dDiag ω) := by
  have hm := hz.pressure hp hq K g
  rw [← hw.value,corr_density] at hm
  linarith only [hm]

end FrustratedXXZ.Trial.Double
