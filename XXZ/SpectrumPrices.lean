module

public import XXZ.SpectrumFit

/-!
# Certified infrared costs for the two tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem price2 (n : ℕ) : fee 2 n ≤ 0.37205 := by
  have he : certificate 2 110 ≤ 744100000000000000000000 := by decide +kernel
  have hc : (certificate 2 110:ℝ) ≤ 744100000000000000000000 := by exact_mod_cast he
  linarith only [hc,check_ge (j:=2) (by decide) n 110]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem price3 (n : ℕ) : fee 3 n ≤ 0.31145 := by
  have he : certificate 3 110 ≤ 622900000000000000000000 := by decide +kernel
  have hc : (certificate 3 110:ℝ) ≤ 622900000000000000000000 := by exact_mod_cast he
  linarith only [hc,check_ge (j:=3) (by decide) n 110]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem price5 (n : ℕ) : fee 5 n ≤ 0.24614 := by
  have he : certificate 5 110 ≤ 492280000000000000000000 := by decide +kernel
  have hc : (certificate 5 110:ℝ) ≤ 492280000000000000000000 := by exact_mod_cast he
  linarith only [hc,check_ge (j:=5) (by decide) n 110]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem price6 (n : ℕ) : fee 6 n ≤ 0.22588 := by
  have he : certificate 6 110 ≤ 451760000000000000000000 := by decide +kernel
  have hc : (certificate 6 110:ℝ) ≤ 451760000000000000000000 := by exact_mod_cast he
  linarith only [hc,check_ge (j:=6) (by decide) n 110]

end XY.Square.Momentum.Spectrum
