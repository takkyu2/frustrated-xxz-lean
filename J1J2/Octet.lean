module

public import J1J2.OctProgram
public import J1J2.Test0
public import J1J2.Test1
public import J1J2.Test2
public import J1J2.Test3

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Octet

open Sector

variable {ω : State} {K g c d e f Q x : ℝ}

theorem rec0 : Record Test0.terms Test0.sheet 49038403 2221875 (-13647944) 426220 5220550 := by
  unfold Record
  decide +kernel

theorem rec1 : Record Test1.terms Test1.sheet 35389295 4789372 (-7966106) (-206761) 4091891 := by
  unfold Record
  decide +kernel

theorem rec2 : Record Test2.terms Test2.sheet 23909852 7538153 (-2500000) 0 3354156 := by
  unfold Record
  decide +kernel

theorem rec3 : Record Test3.terms Test3.sheet 22367687 4520097 (-2500000) 0 2832932 := by
  unfold Record
  decide +kernel

theorem atom (hk : 0 ≤ K) (hu : K ≤ 0.46) (hg : 0 ≤ g) (hl : g ≤ limit K)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) : 1/5000 ≤ bx ω :=
  Walls.atom hk hu hg hl hw hb
    (program Test0.checked rec0 Test1.checked rec1 Test2.checked rec2 Test3.checked rec3 hw.1 hb)

theorem order (hk : 0 ≤ K) (hu : K ≤ 0.46) (hg : 0 ≤ g) (hl : g ≤ limit K)
    (hw : Ground (1/2) K g ω) : 2*(1/5000) ≤ bX ω + bY ω := by
  obtain ⟨ξ,hξ,hb,he⟩ := twirl_physical hw
  rw [← he]
  exact mul_le_mul_of_nonneg_left (atom hk hu hg hl hξ hb) (by norm_num)

end Octet
end FrustratedXXZ
