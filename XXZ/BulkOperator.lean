module

public import XXZ.Periodic
public import XXZ.Accurate

/-!
# The Lie algebra of extensive families on all periodic sides
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


abbrev BulkOp := (L : ℕ) → Op (Site L)
abbrev Observer := BulkOp →ₗ[ℝ] ℝ

def bracket (A B : BulkOp) : BulkOp := A*B - B*A

def comm (G : BulkOp) : Module.End ℝ BulkOp where
  toFun := bracket G
  map_add' := by intros; simp only [bracket,mul_add,add_mul]; abel
  map_smul' := by
    intro r A
    simp [bracket,smul_sub]

def LocalSum (A : BulkOp) := ∃ (d : ℕ) (C : ℝ), ∀ L, Budget d C (A L)

variable {A B G T : BulkOp} {a b c : ℝ} {d e : ℕ}

theorem bracket_apply (A B : BulkOp) (L : ℕ) : bracket A B L = adOp (A L) (B L) := rfl
theorem comm_apply (G A : BulkOp) : comm G A = bracket G A := rfl

theorem comm_power (G A : BulkOp) (L n : ℕ) :
    ((comm G)^n) A L = ((ad (G L))^n) (A L) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' (ad _),mul_apply_eq_comp,mul_apply_eq_comp,
      comm_apply,bracket_apply,ad_apply,ih]

theorem bracket_star (A B : BulkOp) : star (bracket A B) = bracket (star B) (star A) := by
  simp [bracket]

theorem swap (A B : BulkOp) : bracket A B = -bracket B A := by simp [bracket]

namespace LocalSum

theorem bound (h : LocalSum A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L, ‖A L‖ ≤ C*volume L := by
  obtain ⟨d,C,h⟩ := h
  exact ⟨C,(h 0).1,fun L => (h L).bound⟩

theorem zero : LocalSum 0 := ⟨0,0,fun _ => Budget.zero _⟩

theorem add (h : LocalSum A) (k : LocalSum B) : LocalSum (A+B) := by
  obtain ⟨d,c,h⟩ := h
  obtain ⟨e,f,k⟩ := k
  exact ⟨max d e,c+f,fun i => (h i).plus (k i)⟩

theorem neg (h : LocalSum A) : LocalSum (-A) := by
  obtain ⟨d,c,h⟩ := h
  exact ⟨d,c,fun i => (h i).neg⟩

theorem sub (h : LocalSum A) (k : LocalSum B) : LocalSum (A-B) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem scale (h : LocalSum A) (z : ℂ) : LocalSum (z • A) := by
  obtain ⟨d,c,h⟩ := h
  exact ⟨d,‖z‖*c,fun i => (h i).scale z⟩

theorem real (h : LocalSum A) (r : ℝ) : LocalSum (r • A) := by
  simpa only [Complex.coe_smul] using h.scale r

theorem adj (h : LocalSum A) : LocalSum (star A) := by
  obtain ⟨d,c,h⟩ := h
  exact ⟨d,c,fun i => (h i).adj⟩

theorem br (h : LocalSum A) (k : LocalSum B) : LocalSum (bracket A B) := by
  obtain ⟨d,c,h⟩ := h
  obtain ⟨e,f,k⟩ := k
  exact ⟨d+e,2*((d:ℝ)+e)*c*f,fun i => (h i).ad (k i)⟩

theorem power (h : LocalSum G) (k : LocalSum A) (n : ℕ) : LocalSum (((comm G)^n) A) := by
  induction n with
  | zero => exact k
  | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact h.br ih

theorem sum {ι : Type} {f : ι → BulkOp} (s : Finset ι) (h : ∀ i ∈ s, LocalSum (f i)) :
    LocalSum (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end LocalSum

end XY.Square.Pulse
