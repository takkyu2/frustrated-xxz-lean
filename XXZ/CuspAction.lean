module

public import XXZ.CuspJump

/-!
# Evaluation of the projected local derivative on a torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset Matrix NormedSpace Selection Pulse.Iso
open scoped ComplexOrder Matrix.Norms.Operator

variable {t K μ h β E : ℝ} {L : ℕ} {η : State}
  {q : Box t K μ} {s : Series t K μ η} {X : Type} [Fintype X]
  {A B : Op X} {i j k : Cell} {d b : Bool}

theorem kill (x : X) (d : Bool) : gate x d * ladder x d = 0 := by
  rw [gate,mul_assoc,ladder_nilpotent,mul_zero]

theorem keep (x : X) (d : Bool) : gate x d * gate x d = gate x d := by
  have h : gate x d * gate x (!d) = 0 := by
    change gate x d * (ladder x (!(!d)) * ladder x (!d)) = 0
    rw [Bool.not_not,← mul_assoc,kill,zero_mul]
  simpa only [mul_add,h,add_zero,mul_one] using congrArg (gate x d * ·) (gate_sum x d)

theorem move {x y : X} (hn : x ≠ y) (d : Bool) (B : Op X) :
    gate x d * jump x y d * (ladder x d * B) = gate x d * (ladder y d * B) := by
  have hu : jump x y d * ladder x d = gate x d * ladder y d := by
    rw [jump,mul_assoc,ladder_commute hn.symm,← mul_assoc,gate]
  rw [← mul_assoc _ _ B,mul_assoc _ (jump x y d),hu,← mul_assoc,keep,mul_assoc]

def duo (j i : Cell) (d : Bool) : Word Cell := [(j,d),(i,d)]

theorem project_duo (L : ℕ) (i j : Cell) (d : Bool) :
    wordOp (relabel (project L) (duo j i d)) = ladder (project L j) d * ladder (project L i) d := by
  simp [duo,relabel]

open Expansion

theorem forward (q : Box t K (2*K)) (i j : Cell) (d : Bool) :
    -Expansion.layer (field t K (2*K) 0) (fun w => q.state (mask j d ++ w)) (duo j i d) =
    ev q.v (gate (project q.L j) d * Crown.evolution t K q.L *
      (ladder (project q.L j) d * ladder (project q.L i) d)) := by
  have he : (fun w => q.state (mask j d ++ w)) = Time.pair q (mask j d) 0 :=
    funext fun w => (Time.pair_zero _ _ _).symm
  rw [he,Time.read_pair,Expansion.layer_eq,field_total,readAt,Time.at_zero,Time.at_zero,Upper.kernel_zero,
    mul_one,project_gate,project_duo]
  change -ev q.v (_ * adOp (fieldOp t K (2*K) 0 q.L) _) = _
  rw [fieldOp,Complex.ofReal_zero,zero_smul,sub_zero,Crown.evolution_eq,adOp,mul_sub,
    ← mul_assoc _ (ladder _ _ * _),← mul_assoc (gate _ _) (ladder _ _),kill,
    zero_mul,zero_mul,sub_zero,← mul_assoc,mul_neg,neg_mul]
  rw [← neg_one_smul ℂ (_ * _ * _),ev_smul,neg_one_mul]

end XY.Square.Cusp
