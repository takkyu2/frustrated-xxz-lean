module

public import XXZ.FacetInteraction

/-!
# The reflected Hamiltonian inside each half and on a cut bond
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

theorem neg_l (ha : d.Acting A P 1) : d.Acting (-A) (-P) 1 := by
  intro ψ
  have h := ha ψ
  simp only [neg_mulVec,Matrix.neg_mul,conjTranspose_one,mul_one] at *
  rw [← h]
  rfl

theorem neg_r (ha : d.Acting A 1 P) : d.Acting (-A) 1 (-P) := by
  intro ψ
  have h := ha ψ
  simp only [neg_mulVec,one_mul,Matrix.mul_neg,conjTranspose_neg] at *
  rw [← h]
  rfl

theorem through (d : Cut X I) (ht : 0 ≤ t) (hk : 0 ≤ K) (i : I) :
    Twin d (link t K (d.l i) (d.r i)) := by
  have h : Twin d (hop (d.l i) (d.r i)) := cross (d.act_l i true) (d.act_r i false)
  have k : Twin d (hop (d.r i) (d.l i)) := by
    rw [hop,ladder_commute (d.dis i i).symm]
    exact cross (d.act_l i false) (d.act_r i true)
  have hb : Twin d (-zz (d.l i) (d.r i)) := by
    have hv := neg_r (d.act_zr i)
    rw [neg_neg] at hv
    rw [zz,← Matrix.mul_neg]
    exact cross (d.act_zl i) hv
  rw [link,sub_eq_add_neg]
  exact ((h.add k).scale ht).add ((((one d).scale (by norm_num : (0:ℝ) ≤ 1/4)).add hb).scale hk)

theorem within (d : Cut X I) (ht : 0 ≤ t) (hk : 0 ≤ K) {i j : I} (hne : i ≠ j) :
    Grows d (link t K (d.l i) (d.l j) + link t K (d.r i) (d.r j)) := by
  have h := mirrored (d.act_hl i j) (d.act_hr hne.symm)
  have k := mirrored (d.act_hl j i) (d.act_hr hne)
  have z := mirrored (neg_l (d.act_zzl i j)) (neg_r (d.act_zzr i j))
  have o := ((one d).scale (by norm_num : (0:ℝ) ≤ 1/4)).grows
  convert ((h.add k).scale ht).add (((o.add o).add z).scale hk) using 1
  simp only [link,zz,smul_add,smul_sub,smul_neg]
  abel

end XY.Square.Facet
