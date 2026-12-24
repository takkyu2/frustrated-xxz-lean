module

public import J1J2.Calibrate

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace CuspBound

open Cusp Time Expansion Selection Pulse.Iso Neel
open scoped ComplexOrder

variable {η : State} {i j k : Cell} {b d : Bool} {y z : ℝ}
variable {s : Series (1/2) 1 (2*1) η}

theorem zone : Zone (1/2) 1 := ⟨by norm_num,by norm_num⟩

/-- Imaginary-time transport across a single nearest-neighbor bond uses nonnegative
matrix entries only in the unfrustrated reference model at g = 0. -/
theorem drift (s : Series (1/2) 1 (2*1) η) (i j : Cell) (b d : Bool) :
    (1/2) * (η (mask j d ++ duo (j+step b) i d)).re ≤
    (-Expansion.layer (field (1/2) 1 (2*1) 0)
      (fun w => η (mask j d ++ w)) (duo j i d)).re := by
  let w := mask j d ++ duo (j+step b) i d
  let C := field (1/2) 1 (2*1) 0
  let F (ξ : State) := fun u => ξ (mask j d ++ u)
  have hc : Continuous F := continuous_pi fun u => continuous_apply _
  have hu := tendsto_pi_nhds.mp
    (((continuous_layer (C:=fun _ : State => C) continuous_const hc).tendsto η).comp s.tends)
    (duo j i d)
  have hh : ((1/2:ℝ):ℂ) * η w ≤ -Expansion.layer C (F η) (duo j i d) :=
    le_of_tendsto_of_tendsto' ((tendsto_pi_nhds.mp s.tends w).const_mul ((1/2:ℝ):ℂ)) hu.neg
      (fun m => Cusp.lower (s.p m) zone.pos (by norm_num) i j b d)
  rw [Complex.le_def,Complex.re_ofReal_mul] at hh
  exact hh.1

theorem sandwich {P : TableFlow} (hs : ∀ n, PureField (s.p n)) (hm : Approximates s P)
    (j : Cell) (d : Bool) (v : Word Cell) (hy : 0 ≤ y) :
    0 ≤ (P (mask j d) y v).re ∧ (P (mask j d) y v).re ≤ (η v).re := by
  have hn (b) : 0 ≤ P (mask j b) y v :=
    ge_of_tendsto' (hm _ _ _ hy) (fun n => pair_nn (hs n) zone.pos (by norm_num) hy _ _)
  have he : P (mask j d) y v + P (mask j (!d)) y v = η v :=
    tendsto_nhds_unique (((hm _ _ _ hy).add (hm _ _ _ hy)).congr fun n =>
      Cusp.split (hs n) zone hy j d v) (tendsto_pi_nhds.mp s.tends v)
  exact ⟨(Complex.nonneg_iff.mp (hn d)).1,(Complex.le_def.mp
    ((le_add_of_nonneg_right (hn (!d))).trans_eq he)).1⟩

theorem cost_eq (i j : Cell) (d : Bool) :
    Time.slope (Expansion.B (1/2) 1 (2*1)) (duo j i d) = 1259712 := by
  norm_num [Time.slope,Expansion.B,Expansion.Index,duo]

end CuspBound
end FrustratedXXZ
