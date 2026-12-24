module

public import J1J2.MomentRat

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Moment

open Real

variable {i j n : ℕ}

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem digits00 : 1285764495/1000000000 ≤ amountQ 0 0 (11/12) (7/40) ∧
    amountQ 0 0 (11/12) (179/1000) ≤ 1285764499/1000000000 := by
  decide +kernel

theorem base00 :
    1285764495/1000000000 ≤ entry 0 0 ∧ entry 0 0 ≤ 1285764499/1000000000 := by
  have h := bound digits00
  norm_num at h
  norm_num
  apply h
  · intro x hx
    unfold diff correction above below
    norm_num
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity
  intro x hx
  unfold diff correction above below
  norm_num
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem digits10 : 747951963/1000000000 ≤ amountQ 1 0 (19/12) (-31/250) ∧
    amountQ 1 0 (19/12) (-3/25) ≤ 747951967/1000000000 := by
  decide +kernel

theorem base10 :
    747951963/1000000000 ≤ entry 2 0 ∧ entry 2 0 ≤ 747951967/1000000000 := by
  have h := bound digits10
  norm_num at h
  norm_num
  apply h
  · intro x hx
    unfold diff correction above below
    norm_num
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity
  intro x hx
  unfold diff correction above below
  norm_num
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem digits11 : 467766052/1000000000 ≤ amountQ 1 1 (9/4) (-79/500) ∧
    amountQ 1 1 (9/4) (-31/200) ≤ 467766055/1000000000 := by
  decide +kernel

theorem base11 :
    467766052/1000000000 ≤ entry 2 2 ∧ entry 2 2 ≤ 467766055/1000000000 := by
  have h := bound digits11
  norm_num at h
  norm_num
  apply h
  · intro x hx
    unfold diff correction above below
    norm_num
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity
  intro x hx
  unfold diff correction above below
  norm_num
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

end TorusFee.Moment
end FrustratedXXZ
