module

public import J1J2.CuspDerivative
public import J1J2.CuspBonus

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

theorem six : Within 6 (field (1/2) 1 (2*1) 0) := by
  norm_num [Within,Index,Fintype.sum_sum_type,Fintype.sum_prod_type,field]

theorem one_sided (hs : ∀ n, PureField (s.p n)) (i j : Cell) (b d : Bool) :
    (1/2:ℝ)^36 * ((1/2) * (η (mask j d ++ duo (j+step b) i d)).re) ≤
      4*((η (duo j i d)).re + (1/2:ℝ)^16385) := by
  obtain ⟨P,hp,hm⟩ := Time.orbit hs zone
  have hh : (0:ℝ) < (1/2:ℝ)^36 := by positivity
  have ht := Taylor.derivative_bound (Time.eqn hp (mask j d)) six
    (by norm_num) (w:=duo j i d) (by simp [duo])
    (fun y => sandwich hs hm j d (duo j i d) (y:=y))
    (by decide : 0 < 8192) hh (by norm_num)
  have he : P (mask j d) 0 = fun w => η (mask j d ++ w) := funext (hp.1 _)
  rw [he] at ht
  exact (mul_le_mul_of_nonneg_left (drift s i j b d) hh.le).trans ht

theorem propagation (hs : ∀ n, PureField (s.p n)) (hl : Local η) (hn : 0 ≠ j) (b : Bool) :
    (1/2:ℝ)^40 * signal η (j+step b) ≤ signal η j + (1/2:ℝ)^16385 := by
  have hm : j ≠ j + step b := by simpa using (step_ne b).symm
  have ht := one_sided hs 0 j b true
  have hf := one_sided hs 0 j b false
  have ha : (η (duo j 0 true)).re = (η (duo j 0 false)).re := by
    simpa using congrArg Complex.re (Cusp.adjoint hl hn false)
  rw [ha] at ht
  unfold signal
  rw [← Cusp.complement s j false,Complex.add_re,Bool.not_false,flip s hl hn hm]
  generalize (1/2:ℝ)^16385 = E at *
  linarith only [ht,hf]


end CuspBound
end FrustratedXXZ
