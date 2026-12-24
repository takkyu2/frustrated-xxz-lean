module

public import J1J2.PacketProgram
public import J1J2.Witness0
public import J1J2.Witness1
public import J1J2.Witness2
public import J1J2.Witness3
public import J1J2.Witness4
public import J1J2.Witness5

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Packet

open Sector

variable {ω : State} {K g r c d e f x y Q : ℝ}

theorem rec0 : Record Witness0.terms Witness0.sheet 59075364 2133303 (-17044812) 471905 6170109 := by
  unfold Record
  decide +kernel

theorem rec1 : Record Witness1.terms Witness1.sheet 45594890 5021029 (-11349353) (-303731) 5093737 := by
  unfold Record
  decide +kernel

theorem rec2 : Record Witness2.terms Witness2.sheet 36604890 6942811 (-7344193) (-530555) 4432522 := by
  unfold Record
  decide +kernel

theorem rec3 : Record Witness3.terms Witness3.sheet 31682206 8204579 (-4602477) (-376295) 4167889 := by
  unfold Record
  decide +kernel

theorem rec4 : Record Witness4.terms Witness4.sheet 28211457 8895416 (-2400000) 0 4011651 := by
  unfold Record
  decide +kernel

theorem rec5 : Record Witness5.terms Witness5.sheet 26462757 4735918 (-2400000) 0 3361713 := by
  unfold Record
  decide +kernel

theorem atom (hk : 0 ≤ K) (hu : K ≤ 0.485) (hg : 0 ≤ g) (hl : g ≤ frontier K)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) : 1/5000 ≤ bx ω :=
  Walls.atom hk hu hg hl hw hb
    (program Witness0.checked rec0 Witness1.checked rec1 Witness2.checked rec2
      Witness3.checked rec3 Witness4.checked rec4 Witness5.checked rec5 hw.1 hb)

theorem order (hk : 0 ≤ K) (hu : K ≤ 0.485) (hg : 0 ≤ g) (hl : g ≤ frontier K)
    (hw : Ground (1/2) K g ω) : 2*(1/5000) ≤ bX ω + bY ω := by
  obtain ⟨ξ,hξ,hb,he⟩ := twirl_physical hw
  rw [← he]
  exact mul_le_mul_of_nonneg_left (atom hk hu hg hl hξ hb) (by norm_num)

end Packet
end FrustratedXXZ
