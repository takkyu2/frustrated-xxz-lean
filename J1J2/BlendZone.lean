module

public import J1J2.BlendRegion

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Blend

variable {I : Type} [Fintype I] {K g c d e f : ℝ} {ω : State}


def Stamp.weight (s : Stamp) : ℤ :=
  (100000000000000+s.m/2)/s.m

def Stamp.usable (s : Stamp) := s.goal = 2 ∧ 0 < s.mass ∧ 0 ≤ s.m ∧ 0 < s.weight

instance (s : Stamp) : Decidable s.usable := by unfold Stamp.usable; infer_instance

theorem Stamp.outside {s : Stamp} (h : s.usable) (ha : Affordable s.p)
    (hv : s.BaseBound) (k r : ℤ) :
    Excludes (1/5000) (s.point k r s.weight) := by
  have he : s.beta = 1/5000 := by rw [Stamp.beta,h.1]; norm_num
  rw [← he]
  intro K g ω hk
  exact Stamp.exclusion ha hv h.2.1 h.2.2.1 k r _ h.2.2.2 (ω:=ω) (g:=g) hk

def zone (k high low : ℤ) (a b : Stamp) : Edge :=
  ⟨k,high,low,a.card a.weight,b.card b.weight⟩

theorem zone_ok {k high low : ℤ} {a b : Stamp}
    (ha : a.usable) (hb : b.usable) (hx : Affordable a.p) (hy : Affordable b.p)
    (h : a.BaseBound) (h' : b.BaseBound) :
    (zone k high low a b).valid (1/5000) :=
  ⟨a.outside ha hx h k high,b.outside hb hy h' k low⟩

end Blend
end FrustratedXXZ
