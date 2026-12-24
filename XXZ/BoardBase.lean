module

public import XXZ.BoardGate

/-!
# The positive excess interaction on both directions of every even torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}


theorem two_tilt (i j : X) : (2:ℂ) • tilt i j = 1 - vertical i * vertical j := by
  simp only [vertical,two_smul,tilt,sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add]
  abel

theorem Bridge.tilt (h : Bridge U) (hl : Even (L+3)) (i : Site L) (d : Bool) :
    (2:ℂ) • act U (Disk.tilt i (i+project L (step d))) =
      1 + Wsite i * Wsite (i+project L (step d)) := by
  rw [← act_smul,two_tilt,act_sub,h.gate.one,h.gate.act_mul,h.turn,h.turn,
    color_step hl,smul_mul_assoc,mul_smul_comm,smul_smul,← Complex.ofReal_mul,
    mul_neg,color_unit,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,sub_neg_eq_add]

def surcharge (L : ℕ) :=
  ∑ i : Site L, ∑ d : Bool, (1 + Wsite i * Wsite (i+project L (step d)))

theorem base_repr (t K : ℝ) (L : ℕ) :
    base t K (2*K) L = base t (2*t) (4*t) L +
      (((K-2*t)/2:ℝ):ℂ) • ∑ i : Site L, ∑ d : Bool, tilt i (i+project L (step d)) := by
  rw [Iso.tilt_sum]
  simp only [base,Pi.neg_apply,hamiltonian,sum_sub_distrib,← smul_sum,numOp,← Complex.coe_smul]
  push_cast
  module

theorem Bridge.base_eq (h : Bridge U) (hl : Even (L+3)) (t K : ℝ) :
    act U (base t K (2*K) L) =
      base t (2*t) (4*t) L + (((K-2*t)/4:ℝ):ℂ) • surcharge L := by
  have he : act U (base t (2*t) (4*t) L) = base t (2*t) (4*t) L := by
    rw [Iso.base_iso,sub_self,zero_smul,add_zero,← Complex.coe_smul]
    simp only [Iso.edges,act_smul,XY.act_sum,h.fixed]
  rw [base_repr,act_add,he,act_smul]
  congr 1
  simp only [surcharge,XY.act_sum,smul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun d _ => ?_
  rw [← h.tilt hl,smul_smul,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_mul]
  congr 2
  ring

theorem Bridge.stable (h : Bridge U) (hl : Even (L+3)) (ht : 0 ≤ t) (hk : 2*t ≤ K)
    (hr : 0 ≤ r) :
    Generates (changeBasis (act U (r • base t K (2*K) L))) := by
  rw [← Complex.coe_smul,act_smul,h.base_eq hl,smul_add,basis_add]
  apply Generates.add
  · simpa [base,fieldOp] using
      (field_gen ht (show |2*t| ≤ 2*t by rw [abs_of_nonneg (by positivity)]) (4*t) 0 hr L)
  rw [smul_smul,← Complex.ofReal_mul,surcharge,smul_sum,basis_sum]
  apply Generates.sum
  intro i _
  rw [smul_sum,basis_sum]
  exact Generates.sum _ fun d _ => longitudinal_gen (neighbor_ne _ _ _)
    (mul_nonneg hr (div_nonneg (sub_nonneg.mpr hk) (by norm_num)))

end Axis

end XY.Square.Pulse
