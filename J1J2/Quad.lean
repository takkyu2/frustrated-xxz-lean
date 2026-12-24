module

public import J1J2.QuadLocal
public import J1J2.CrossQuad0
public import J1J2.CrossQuad1
public import J1J2.CrossQuad2

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Quad

open TorusFee

variable {ω : State} {c d e f K g r X Y Z x : ℝ}

theorem atom (hk : 0 ≤ K) (hu : K ≤ 0.365) (hg : 0 ≤ g) (hl : g ≤ threshold K)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) : 1/5000 ≤ bx ω :=
  Walls.atom hk hu hg hl hw hb
    (program Turn.CrossQuad0.checked Turn.CrossQuad1.checked Turn.CrossQuad2.checked hw.1 hb)

theorem order (hk : 0 ≤ K) (hu : K ≤ 0.365) (hg : 0 ≤ g) (hl : g ≤ threshold K)
    (hw : Ground (1/2) K g ω) : 2*(1/5000) ≤ bX ω + bY ω := by
  obtain ⟨ξ,hξ,hb,he⟩ := twirl_physical hw
  rw [← he]
  exact mul_le_mul_of_nonneg_left (atom hk hu hg hl hξ hb) (by norm_num)

end Quad
end FrustratedXXZ
