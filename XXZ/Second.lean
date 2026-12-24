module

public import XXZ.KernelTest

/-!
# Two by two minors through a string of time slices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

open Finset
variable {X : Type} [Fintype X]
def minor (A : Op X) (i j k l : Config X) := A i k * A j l - A i l * A j k

theorem left_minor (A B : Op X) (i j k l : Config X) : minor (A * B) i j k l =
    ∑ s, ∑ t, A i s * A j t * minor B s t k l := by
  simp only [minor,Matrix.mul_apply,sum_mul]
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  ring

def wt (σ : Config X) : ℕ := ∑ i, if σ i then 1 else 0
def damp (X : Type) [Fintype X] (z : ℂ) : Op X := diag (fun _ => z)

theorem mono_const (z : ℂ) (σ : Config X) :
    mono (fun _ => z) σ = z ^ wt σ := by
  rw [mono,wt,Finset.prod_congr rfl (g := fun i => z^(if σ i then 1 else 0 : ℕ))
    (by intro i _; cases σ i <;> simp [leg]),Finset.prod_pow_eq_pow_sum]

theorem wt_pos {σ : Config X} (h : σ ≠ emptyBits X) : 0 < wt σ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change σ i ≠ false at hi
  exact lt_of_lt_of_le (by simp [hi] : 0 < (if σ i then 1 else 0 : ℕ))
    (single_le_sum (f := fun j => if σ j then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ _))

def slices (A : Op X) (n : ℕ) (z : ℂ) := (A * damp X z)^n

theorem slices_entry (A : Op X) (n : ℕ) (z : ℂ) (i j : Config X) :
    slices A (n+1) z i j = ∑ k, A i k * z ^ wt k * slices A n z k j := by
  rw [slices,pow_succ',Matrix.mul_apply]
  simp only [slices,damp,diag,Matrix.mul_diagonal,mono_const]

theorem diff_slice (A : Op X) (n : ℕ) (i j : Config X) :
    Differentiable ℂ (fun z => slices A n z i j) := by
  induction n generalizing i j with
  | zero => simp only [slices,pow_zero]; fun_prop
  | succ n ih =>
    simp only [slices_entry]
    fun_prop

theorem slice_nz [DecidableEq X] {A : Op X} (ha : Stable A) (hu : IsUnit A) (n : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : NZ (slices A n z) := by
  have hs : Stable (damp X z) := Or.inl (diag_nz fun _ => hz)
  apply Stable.nz ((ha.mul hs).pow n)
  by_cases hz' : z = 0
  · subst z
    have he : corner (slices A n 0) = corner A ^ n := by
      induction n with
      | zero => simp [slices,corner]
      | succ n ih =>
        rw [pow_succ',← ih]
        unfold corner
        rw [slices_entry]
        simp [← mono_const,show (fun _ : X => (0:ℂ)) = 0 from rfl,mono_zero,ite_mul,mul_ite]
    intro e
    exact pow_ne_zero n (ha.nz hu.ne_zero).corner_ne
      (he.symm.trans (show corner (slices A n 0) = 0 by unfold slices; rw [e]; rfl))
  have hd : IsUnit (damp X z) := by
    apply Matrix.isUnit_diagonal.mpr
    apply Pi.isUnit_iff.mpr
    intro k
    rw [mono_const]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hz')
  exact ((hu.mul hd).pow n).ne_zero

def stripped (A R : Op X) (k l : Config X) : ℕ → Config X → Config X → ℂ → ℂ
  | 0, i, j, _ => minor R i j k l
  | n+1, i, j, z =>
    ∑ s, ∑ t, A i s * A j t * z^(wt s + wt t - 1) * stripped A R k l n s t z

theorem diff_stripped (A R : Op X) (k l : Config X) (n : ℕ) (i j : Config X) :
    Differentiable ℂ (stripped A R k l n i j) := by
  induction n generalizing i j with
  | zero => simp only [stripped]; fun_prop
  | succ n ih =>
    simp only [stripped]
    fun_prop

theorem factor_stripped (A R : Op X) (k l : Config X) (n : ℕ) (i j : Config X) (z : ℂ) :
    minor (slices A n z * R) i j k l = z^n * stripped A R k l n i j z := by
  induction n generalizing i j with
  | zero => simp [slices,stripped]
  | succ n ih =>
    rw [show slices A (n+1) z = (A * damp X z) * slices A n z from pow_succ' _ _,
      mul_assoc,left_minor,stripped]
    simp only [damp,diag,Matrix.mul_diagonal,mono_const,mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    by_cases h : s=t
    · subst t
      have e : minor (slices A n z * R) s s k l = 0 := by unfold minor; ring
      have e' := (ih s s).symm.trans e
      rw [e,mul_zero,pow_succ,show z^n*z*(A i s*A j s*z^(wt s+wt s-1)*stripped A R k l n s s z) =
        z*(A i s*A j s*z^(wt s+wt s-1))*(z^n*stripped A R k l n s s z) by ring,e',mul_zero]
    have hp : 1 ≤ wt s + wt t := by
      by_cases he : s = emptyBits X
      · have := wt_pos (show t ≠ emptyBits X from fun ht => h (he.trans ht.symm))
        omega
      have := wt_pos he
      omega
    have he : z ^ wt s * z ^ wt t = z * z^(wt s + wt t - 1) := by
      rw [← pow_add,← pow_succ',Nat.sub_add_cancel hp]
    rw [ih,pow_succ]
    linear_combination A i s * A j t * z^n * stripped A R k l n s t z * he

end XY.Square.Disk
