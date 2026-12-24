module

public import XXZ.TimeRotate

/-!
# Exact invariance of the isotropic bond under a staggered rotation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Time

open Expansion Finset Set Matrix
open scoped Matrix.Norms.L2Operator

variable {t K μ h E r s y a b D : ℝ} {ω η : State} {u v w : Word Cell}
  {c d : Weights} {F G : ℝ → State} {P Q : TableFlow}

open Neel
variable {L : ℕ} {X : Type} [Fintype X] {g : X → ℂ} {z : ℂ}
  {R S : State → State} {U V : Op (Site L)}

open Pulse.Iso

theorem phase_hop (hg : ∀ i, ‖g i‖ = 1) (i j : X) :
    act (phases g) (hop i j) = (conj (g i) * g j) • hop i j := by
  simpa [wordPhase,hop] using phase_right hg [(i,true),(j,false)]

theorem phase_num (hg : ∀ i, ‖g i‖ = 1) (i : X) :
    act (phases g) (hop i i) = hop i i := by
  rw [phase_hop hg,mul_comm,unit_mul_conj (hg i),one_smul]

theorem phase_tilt (hg : ∀ i, ‖g i‖ = 1) (i j : X) :
    act (phases g) (Disk.tilt i j) = Disk.tilt i j := by
  rw [Disk.tilt,act_sub,act_add,act_smul,(phase_gate hg).act_mul,phase_num hg,phase_num hg]

theorem phase_edge (hz : ‖z‖ = 1) (i j : X) :
    act (phases fun _ => z) (Pulse.Iso.edge i j) = Pulse.Iso.edge i j := by
  have h : ∀ _ : X, ‖z‖ = 1 := fun _ => hz
  rw [Pulse.Iso.edge,act_add,act_add,phase_tilt h,phase_hop h,phase_hop h,
    show conj z * z = 1 by rw [mul_comm]; exact unit_mul_conj hz,one_smul,one_smul]

def reflected (i j : X) := -hop i j + -hop j i + Disk.tilt i j

theorem flip_edge (hg : ∀ i, ‖g i‖ = 1) {i j : X} (he : conj (g i) * g j = -1) :
    act (phases g) (Pulse.Iso.edge i j) = reflected i j ∧ act (phases g) (reflected i j) = Pulse.Iso.edge i j := by
  have hj : conj (g j) * g i = -1 := by simpa [mul_comm] using congrArg conj he
  have hn (A : Op X) : act (phases g) (-A) = -act (phases g) A := by simp [act]
  simp only [Pulse.Iso.edge,reflected,act_add,hn,phase_hop hg,phase_tilt hg,he,hj,neg_one_smul,neg_neg,and_self]

theorem reflect_eq {i j : X} (hn : i ≠ j) :
    reflected i j + reflected i j = 1 - Neel.interaction i j := by
  rw [reflected,Disk.tilt,Neel.interaction_eq,ladder_commute hn false true]
  simp only [hop,two_smul,show (4:ℕ) = 2+2 from rfl,add_smul]
  abel

theorem rotate_reflected {U : Op X} (hu : Rotation a b U) {i j : X} (hn : i ≠ j) :
    act U (reflected i j) = reflected i j := by
  have hh := congrArg (act U) (reflect_eq hn)
  rw [act_add,act_sub,hu.gate.one,hu.interaction,← reflect_eq hn] at hh
  exact (smul_right_injective (Op X) (by norm_num : (2:ℂ) ≠ 0)) (by simpa only [two_smul])

end Time

end XY.Square
