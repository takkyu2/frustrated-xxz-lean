module

public import XXZ.Polarity

/-!
# Stability of the full product after adding the real transverse drives
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Disk Ray Upper

def Allowed (A : BulkOp) :=
  ∀ (L : ℕ) (r : ℝ), Generates (changeBasis (r • A L))

namespace Allowed

variable {A B : BulkOp}

theorem zero : Allowed 0 := by
  intro L r
  simpa [changeBasis] using generates_zero (X := Site L)

theorem real (h : Allowed A) (c : ℝ) : Allowed (c • A) := by
  intro L r
  simpa only [Pi.smul_apply,smul_smul] using h L (r*c)

theorem add (h : Allowed A) (k : Allowed B) : Allowed (A+B) := by
  intro L r
  rw [Pi.add_apply,smul_add,basis_add]
  exact (h _ _).add (k _ _)

theorem sum {ι : Type} {F : ι → BulkOp} (s : Finset ι) (h : ∀ i ∈ s, Allowed (F i)) :
    Allowed (∑ i ∈ s, F i) := by
  intro L r
  rw [Finset.sum_apply,smul_sum,basis_sum]
  exact Generates.sum _ fun i hi => h i hi L r

end Allowed

structure Carrier (G : BulkOp) (B : Signal) (J : ℝ → BulkOp) (Ω : Set ℂ := right) : Prop where
  localG : LocalSum G
  self : star G = G
  regular : ∃ B', Mode B B'
  varies : Varies J
  target : ∀ z, sym (B z) = J z.re
  adj : ∀ x : ℝ, star (B x) = B x
  stable : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) (z : ℂ), z ∈ Ω → ∀ r : ℝ, 0 ≤ r →
    Generates (changeBasis (r • (G L + s^2 • B z L)))

variable {ι : Type} [Fintype ι] {G : BulkOp} {T : ι → Tone} {P : ℝ}

variable {B : Signal} {J : ℝ → BulkOp}

theorem Carrier.runs {Ω : Set ℂ} (h : Carrier G B J Ω) (ht : Chord G T P)
    (hp : ∀ i, Allowed (T i).X ∧ Allowed (T i).Y) : Runs G (force T) B P Ω := by
  obtain ⟨B',hb⟩ := h.regular
  have hf (u : ℝ) : Allowed (force T u) := by
    apply Allowed.sum
    intro i _
    rw [Tone.drive_eq]
    exact ((hp i).1.real _).add ((hp i).2.real _)
  filter_upwards [h.stable] with s hs L _
  refine Schedule.direct (fun u => (differentiable_const _ |>.add
    ((hb.diff L).const_smul (s^2)))) ?_ ?_
  · intro z hz u t hu
    refine ⟨?_,Matrix.isUnit_exp _⟩
    rw [basis_exp,add_right_comm,smul_add,basis_add,smul_smul]
    exact ((hs L z hz t hu).add (hf u L (t*s))).exp
  intro x u
  have hg : (G L)ᴴ = G L := congrFun h.self L
  have he : (B x L)ᴴ = B x L := congrFun (h.adj x) L
  have hh : (force T u L)ᴴ = force T ((P-u:ℝ):ℂ) L := congrFun (ht.reflect u) L
  simp only [conjTranspose_add,conjTranspose_smul,star_trivial,hg,he,hh]

end XY.Square.Pulse
