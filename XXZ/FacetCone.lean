module

public import XXZ.CrownVacancy
public import XXZ.Gaussian

/-!
# Reflection-positive operators as a closed cone of left-right products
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

inductive Twin (d : Cut X I) : Op X → Prop where
  | both {A : Op X} {P : Op I} (h : d.Acting A P P) : Twin d A
  | add {A B : Op X} : Twin d A → Twin d B → Twin d (A+B)
  | scale {r : ℝ} {A : Op X} : 0 ≤ r → Twin d A → Twin d (r • A)
  | lim {f : ℕ → Op X} {A : Op X} : (∀ n, Twin d (f n)) →
      (Tendsto f atTop (𝓝 A)) → Twin d A

theorem one (d : Cut X I) : Twin d 1 := by
  apply Twin.both (P:=1)
  intro ψ
  simp

theorem zero (d : Cut X I) : Twin d 0 := by
  simpa using (one d).scale (le_refl (0:ℝ))

theorem Twin.mul (ha : Twin d A) (hb : Twin d B) : Twin d (A * B) := by
  induction ha with
  | @both A P h =>
    induction hb with
    | both k => exact Twin.both (h.mul k)
    | add _ _ ih ik => rw [Matrix.mul_add]; exact ih.add ik
    | scale hr _ ih => rw [Matrix.mul_smul]; exact ih.scale hr
    | lim hf hh ih => exact Twin.lim ih (tendsto_const_nhds.mul hh)
  | add _ _ ih ik => rw [Matrix.add_mul]; exact ih.add ik
  | scale hr _ ih => rw [Matrix.smul_mul]; exact ih.scale hr
  | lim hf hh ih => exact Twin.lim ih (hh.mul tendsto_const_nhds)

theorem Twin.pow (ha : Twin d A) (n : ℕ) : Twin d (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one d
  | succ n ih => rw [pow_succ]; exact ih.mul ha

def Grows (d : Cut X I) (A : Op X) : Prop :=
  ∃ f : ℝ → Op X, f 0 = 1 ∧ HasDerivAt f A 0 ∧ ∀ s : ℝ, 0 ≤ s → Twin d (f s)

theorem Grows.exp (ha : Grows d A) : Twin d (NormedSpace.exp A) := by
  obtain ⟨f,h,hf,hs⟩ := ha
  exact Twin.lim (fun n => (hs (Disk.dt n) (by unfold Disk.dt; positivity)).pow n)
    (Disk.product_limit hf h)

theorem Grows.add (ha : Grows d A) (hb : Grows d B) : Grows d (A+B) := by
  obtain ⟨f,h,hf,hs⟩ := ha
  obtain ⟨g,k,hg,ht⟩ := hb
  exact ⟨f*g,by simp [h,k],by simpa only [h,k,mul_one,one_mul] using! hf.mul hg,
    fun s h' => (hs s h').mul (ht s h')⟩

theorem Twin.grows (ha : Twin d A) : Grows d A := by
  refine ⟨fun s => 1 + s • A,by simp,?_,fun _ hs => (one d).add (ha.scale hs)⟩
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const A).const_add (1:Op X)

end XY.Square.Facet
