module

public import J1J2.IntegerFee

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

variable {L n : ℕ} {x y r g K : ℝ} {p : Site L} {ω : State}

open Real

def Printed (s : Slot) (l u : ℕ) :=
  l * 400000000000000000000 < ticket bottom s 320 326 ∧
  ticket roundW s 320 319 ≤ u * 400000000000000000000

theorem Printed.bounds {s : Slot} {l u : ℕ} (h : Printed s l u) :
    ∀ᶠ n in atTop, (l:ℝ)/10000 ≤ amount s n ∧ amount s n ≤ (u:ℝ)/10000 := by
  have hl : (l:ℝ)*400000000000000000000 < (ticket bottom s 320 326:ℝ) := by
    exact_mod_cast h.1
  have hu : (ticket roundW s 320 319:ℝ) ≤ (u:ℝ)*400000000000000000000 := by
    exact_mod_cast h.2
  have hm (z : ℝ) : z * 400000000000000000000 = z/10000 * scale := by
    unfold scale
    ring
  rw [hm] at hl hu
  have ha := lt_of_mul_lt_mul_right (hl.trans_le (tickets s 320 326).1) scale_pos.le
  have hb := le_of_mul_le_mul_right ((tickets s 320 319).2.trans hu) scale_pos
  have ht := (bin_tends.comp (tendsto_add_atTop_nat 6)).const_mul (2/π)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr ha)),eventually_ge_atTop 320] with n hn he
  change (2/π)*bin (n+6) < _ at hn
  have bl := (balance s he).1
  have bu := (balance s (by omega : 319 ≤ n-1)).2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at bu
  constructor
  · change amount s 320 + (2/π)*bin 326 ≤ _ at bl
    linarith only [bl,hn]
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 2/π)
    (bin_pos _).le)).trans (bu.trans hb)

set_option maxRecDepth 16000 in
theorem band_zero : Printed .constant 5373 5380 := by unfold Printed; decide +kernel

set_option maxRecDepth 16000 in
theorem band_first : Printed .first 3738 3745 := by unfold Printed; decide +kernel

set_option maxRecDepth 16000 in
theorem band_diag : Printed .diagonal 4071 4078 := by unfold Printed; decide +kernel

set_option maxRecDepth 16000 in
theorem band_axial : Printed .axial 3554 3557 := by unfold Printed; decide +kernel

set_option maxRecDepth 16000 in
theorem band_axialFirst : Printed .axialFirst 2840 2844 := by unfold Printed; decide +kernel

set_option maxRecDepth 16000 in
theorem band_axialDiag : Printed .axialDiag 3045 3048 := by unfold Printed; decide +kernel


end TorusFee
end FrustratedXXZ
