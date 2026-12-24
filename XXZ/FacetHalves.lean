module

public import XXZ.FacetCone

/-!
# Infinitesimal generators on the paired halves and across their boundary
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset Matrix NormedSpace Mirror
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] {d : Cut X I} {A B F G : Op X} {P Q : Op I}

theorem Grows.scale (ha : Grows d A) (hr : 0 ≤ a) : Grows d (a • A) := by
  obtain ⟨f,h,hf,hs⟩ := ha
  refine ⟨fun s => f (a*s),by simp [h],?_,fun _ hn => hs _ (mul_nonneg hr hn)⟩
  simpa only [Function.comp_def,mul_one] using!
    (show HasDerivAt f A (a*0) by rwa [mul_zero]).scomp (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).const_mul a)

theorem Grows.sum {Y : Type} (f : Y → Op X) (s : Finset Y) (h : ∀ y, Grows d (f y)) :
    Grows d (∑ y ∈ s, f y) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact (zero d).grows
  | @insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

theorem add_left (ha : d.Acting A P 1) (s : ℝ) :
    d.Acting (1+s • A) (1+s • P) 1 := by
  intro ψ
  simp only [add_mulVec,one_mulVec,smul_mulVec,Matrix.add_mul,one_mul,Matrix.smul_mul,
    conjTranspose_one,mul_one]
  have h := ha ψ
  rw [conjTranspose_one,mul_one] at h
  rw [← h]
  rfl

theorem add_right (ha : d.Acting A 1 P) (s : ℝ) :
    d.Acting (1+s • A) 1 (1+s • P) := by
  intro ψ
  simp only [add_mulVec,one_mulVec,smul_mulVec,Matrix.mul_add,mul_one,one_mul,
    conjTranspose_add,conjTranspose_smul,star_trivial,conjTranspose_one,Matrix.mul_smul]
  have h := ha ψ
  rw [one_mul] at h
  rw [← h]
  rfl

theorem mirrored (ha : d.Acting A P 1) (hb : d.Acting B 1 P) : Grows d (A+B) := by
  have hd (F : Op X) : HasDerivAt (fun s : ℝ => 1 + s • F) F 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const F).const_add (1:Op X)
  refine ⟨fun s => (1+s • A)*(1+s • B),by simp,?_,fun s _ => ?_⟩
  · simpa using! (hd A).fun_mul (hd B)
  apply Twin.both (P:=1+s • P)
  simpa only [mul_one,one_mul] using (add_left ha s).mul (add_right hb s)

theorem cross (ha : d.Acting A P 1) (hb : d.Acting B 1 P) : Twin d (A*B) :=
  Twin.both (P:=P) (by simpa only [mul_one,one_mul] using ha.mul hb)

end XY.Square.Facet
