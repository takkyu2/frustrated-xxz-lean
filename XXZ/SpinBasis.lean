module

public import XXZ.Gate

/-!
# Tensor products of one-spin matrices and the transverse eigenbasis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

open Finset
abbrev Mat := Matrix Bool Bool ℂ

def unit (a b : Bool) : Mat := Matrix.of fun i j => if i=a ∧ j=b then 1 else 0

def rot : Mat := Matrix.of fun i j =>
  if i then (if j then Complex.I else -Complex.I) else 1
def unr : Mat := Matrix.of fun i j =>
  (if j then (if i then -Complex.I else Complex.I) else 1) / 2

theorem rot_left : unr * rot = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [unr,rot,Matrix.mul_apply,div_mul_eq_mul_div] <;> ring

theorem rot_right : rot * unr = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [unr,rot,Matrix.mul_apply,← mul_div_assoc] <;> ring

def form (M : Mat) (x y : ℂ) := ∑ i, ∑ j, M i j * (leg x i * leg y j)
def atSpin (M : Mat) (x y : ℂ) := form (unr * M * rot) x y

def L (x : ℂ) (b : Bool) : ℂ := if b then Complex.I * (1-x) else 1+x
def R (x : ℂ) (b : Bool) : ℂ := if b then -Complex.I * (1-x) else 1+x

theorem unit_form (a b : Bool) (x y : ℂ) :
    atSpin (unit a b) x y = L x a * R y b / 2 := by
  cases a <;> cases b <;>
    simp [atSpin,unit,L,R,form,leg,unr,rot,Matrix.mul_apply,div_mul_eq_mul_div] <;>
    ring_nf
  simp [Complex.I_sq]
  ring

theorem form_one (x y : ℂ) : form 1 x y = 1 + x*y := by
  simp [form,leg,Matrix.one_apply,add_comm]

theorem atSpin_one (x y : ℂ) : atSpin 1 x y = 1 + x*y := by
  rw [atSpin,mul_one,rot_left,form_one]

variable {X : Type} [Fintype X]

def tensor (M : X → Mat) : Op X :=
  Matrix.of fun σ τ => ∏ i, M i (σ i) (τ i)

theorem tensor_mul (M N : X → Mat) :
    tensor M * tensor N = tensor (fun i => M i * N i) := by
  ext σ τ
  simp only [Matrix.mul_apply,tensor,Matrix.of_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i : X => fun b : Bool => M i (σ i) b * N i b (τ i))).symm

@[simp] theorem tensor_one : tensor (fun _ : X => 1) = 1 := by
  ext σ τ
  by_cases h : σ = τ
  · subst τ; simp [tensor]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [Matrix.one_apply_ne h,tensor,Matrix.of_apply]
  exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem tensor_symbol (M : X → Mat) (x y : X → ℂ) :
    symbol (tensor M) x y = ∏ i, form (M i) (x i) (y i) := by
  unfold form
  rw [Fintype.prod_sum]
  unfold symbol
  refine sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sum]
  simp only [tensor,Matrix.of_apply,mono,prod_mul_distrib]

def changeBasis (A : Op X) :=
  tensor (fun _ : X => unr) * A * tensor (fun _ : X => rot)

theorem tensor_change (M : X → Mat) :
    changeBasis (tensor M) = tensor (fun i => unr * M i * rot) := by
  rw [changeBasis,tensor_mul,tensor_mul]

theorem tensor_formula (M : X → Mat) (x y : X → ℂ) :
    symbol (changeBasis (tensor M)) x y = ∏ i, atSpin (M i) (x i) (y i) := by
  rw [tensor_change,tensor_symbol]; rfl

@[simp] theorem basis_one : changeBasis (1 : Op X) = 1 := by
  simp [changeBasis,tensor_mul,rot_left]

theorem basis_mul (A B : Op X) : changeBasis (A * B) = changeBasis A * changeBasis B := by
  let F := tensor (fun _ : X => unr)
  let G := tensor (fun _ : X => rot)
  have he : G * F = 1 := by simp [G,F,tensor_mul,rot_right]
  change F * (A * B) * G = (F * A * G) * (F * B * G)
  simp only [mul_assoc]
  rw [← mul_assoc G F,he,one_mul]

theorem basis_add (A B : Op X) : changeBasis (A+B) = changeBasis A + changeBasis B := by
  simp [changeBasis,add_mul,mul_add]

theorem basis_sub (A B : Op X) : changeBasis (A-B) = changeBasis A - changeBasis B := by
  simp [changeBasis,sub_mul,mul_sub]

theorem basis_smul (c : ℂ) (A : Op X) : changeBasis (c • A) = c • changeBasis A := by
  simp [changeBasis]

theorem basis_sum {ι : Type} (s : Finset ι) (A : ι → Op X) :
    changeBasis (∑ i ∈ s, A i) = ∑ i ∈ s, changeBasis (A i) := by
  simp [changeBasis,mul_sum,sum_mul]

theorem basis_trace (A : Op X) : (changeBasis A).trace = A.trace := by
  rw [changeBasis,Matrix.trace_mul_comm,← mul_assoc,tensor_mul]; simp [rot_right]

def put (x : X) (M : Mat) (i : X) := if i=x then M else 1

theorem local_ladder (x : X) (b : Bool) : tensor (put x (unit b (!b))) = ladder x b := by
  ext σ τ
  rw [tensor,Matrix.of_apply,ladder,Matrix.of_apply]
  rw [← mul_prod_erase _ _ (mem_univ x)]
  by_cases h : ∀ i, i ≠ x → σ i = τ i
  · have he : (∏ i ∈ univ.erase x, put x (unit b (!b)) i (σ i) (τ i)) = 1 := by
      refine prod_eq_one fun i hi => ?_
      have hn := (mem_erase.mp hi).1
      rw [put,ite_eq_right hn,h i hn,Matrix.one_apply_eq]
    have hu : τ = Function.update σ x (!b) ↔ τ x = !b := by
      constructor
      · intro ht; rw [ht,Function.update_self]
      intro ht
      funext i
      by_cases hi : i = x
      · subst i; simp [ht]
      simp [hi,h _ hi]
    rw [he]
    simp [hu,put,unit]
  · push Not at h
    obtain ⟨i,hi,hn⟩ := h
    have he : τ ≠ Function.update σ x (!b) := by
      intro ht
      exact hn (by rw [ht,Function.update_of_ne hi])
    have hs : (∏ i ∈ univ.erase x, put x (unit b (!b)) i (σ i) (τ i)) = 0 := by
      exact prod_eq_zero (mem_erase.mpr ⟨hi,mem_univ i⟩) (by simp [put,hi,hn])
    simp [he,hs]

end XY.Square.Disk
