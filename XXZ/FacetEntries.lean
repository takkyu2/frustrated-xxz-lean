module

public import XXZ.FacetMeans

/-!
# Paired real matrix elements form a Gram kernel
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

theorem elem (ha : d.Acting A P Q) (x y z w : Config I) :
    A (d.join (x,y)) (d.join (z,w)) = P x z * conj (Q y w) := by
  let v : Wave X := Pi.single (d.join (z,w)) 1
  have he (a b : Config I) :
      d.pack v a b = if a = z ∧ b = w then 1 else 0 := by
    change (Pi.single (d.bits (z,w)) 1 : Wave X) (d.bits (a,b)) = _
    simp [Pi.single_apply,Prod.mk.injEq]
  have hu : (d.pack (A *ᵥ v)) x y = A (d.join (x,y)) (d.join (z,w)) := by
    simp [Cut.pack,v,mulVec_apply,dotProduct,Pi.single_apply]
  rw [← hu,ha]
  simp only [Matrix.mul_apply,he,conjTranspose_apply,Complex.star_def,ite_and,
    mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,ite_mul,zero_mul]

def entry (d : Cut X I) (A : Op X) (p q : Config I × Config I) :=
  (A (d.join (p.1,q.1)) (d.join (p.2,q.2))).re

theorem Twin.entry_good (ha : Twin d A) : Good (entry d A) := by
  induction ha with
  | @both A P h =>
    convert (Good.atom (fun p : Config I × Config I => (P p.1 p.2).re)).add
      (Good.atom (fun p : Config I × Config I => (P p.1 p.2).im)) using 1
    funext p q
    simp [entry,elem h,Complex.mul_re]
  | add _ _ ih ik =>
    convert ih.add ik using 1
    funext p q
    simp [entry]
  | scale hr _ ih =>
    convert ih.scale hr using 1
    funext p q
    simp [entry,Complex.real_smul]
  | @lim f A _ ht ih =>
    refine Good.lim ih ?_
    intro p q
    have h : Continuous (fun T : Op X => entry d T p q) :=
      Complex.continuous_re.comp (continuous_apply_apply _ _)
    exact (h.tendsto A).comp ht

end XY.Square.Facet
