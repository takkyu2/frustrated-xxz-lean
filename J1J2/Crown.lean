module

public import J1J2.CrownProgram
public import J1J2.Panel0
public import J1J2.Panel1
public import J1J2.Panel2
public import J1J2.Panel4
public import J1J2.Panel6
public import J1J2.Panel8

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Crown

open Sector

variable {ω : State} {K g r c d e f x y Q : ℝ}

theorem rec0 : Record Panel0.terms Panel0.prices 32640560465 855053192 (-9309004359) 201951824 3375630273 := by
  unfold Record
  decide +kernel

theorem rec1 : Record Panel1.terms Panel1.prices 14226010092 588106124 (-771751935) (-1) 1680885735 := by
  unfold Record
  decide +kernel

theorem rec2 : Record Panel2.terms Panel2.prices 28779725012 1990983151 (-7497677788) (-115047745) 3102617164 := by
  unfold Record
  decide +kernel

theorem rec3 : Record Panel4.terms Panel4.prices 22170861251 3804533561 (-4401689308) (-417547014) 2638319676 := by
  unfold Record
  decide +kernel

theorem rec4 : Record Panel6.terms Panel6.prices 17593850459 4738885906 (-2121304430) (-282303444) 2323652930 := by
  unfold Record
  decide +kernel

theorem rec5 : Record Panel8.terms Panel8.prices 15958122374 5551994190 (-771751937) 0 2320233150 := by
  unfold Record
  decide +kernel

theorem atom (hk : 0 ≤ K) (hu : K ≤ 0.63) (hg : 0 ≤ g) (hl : g ≤ frontier K)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) : 1/5000 ≤ bx ω :=
  Walls.atom hk hu hg hl hw hb
    (program Panel0.checked rec0 Panel1.checked rec1 Panel2.checked rec2
      Panel4.checked rec3 Panel6.checked rec4 Panel8.checked rec5 hw.1 hb)

theorem order (hk : 0 ≤ K) (hu : K ≤ 0.63) (hg : 0 ≤ g) (hl : g ≤ frontier K)
    (hw : Ground (1/2) K g ω) : 2*(1/5000) ≤ bX ω + bY ω := by
  obtain ⟨ξ,hξ,hb,he⟩ := twirl_physical hw
  rw [← he]
  exact mul_le_mul_of_nonneg_left (atom hk hu hg hl hξ hb) (by norm_num)

end Crown
end FrustratedXXZ
