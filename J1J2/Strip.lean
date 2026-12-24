module

public import J1J2.StripLocal
public import J1J2.CrossLo
public import J1J2.CrossHi

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Strip

variable {ω : State} {c d e f K g X Z t a : ℝ}

theorem atom (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g ≤ threshold K)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) : 1/5000 ≤ bx ω :=
  order_of_local hk hg hu hw hb (program Turn.CrossLo.checked Turn.CrossHi.checked hw.1 hb)

theorem order (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g ≤ threshold K)
    (hw : Ground (1/2) K g ω) : 2*(1/5000) ≤ bX ω + bY ω := by
  obtain ⟨ξ,hξ,hb,he⟩ := twirl_physical hw
  rw [← he]
  exact mul_le_mul_of_nonneg_left (atom hk hg hu hξ hb) (by norm_num)

end Strip
end FrustratedXXZ
