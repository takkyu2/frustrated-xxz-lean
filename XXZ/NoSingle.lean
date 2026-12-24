module

public import XXZ.DiagChoice

/-!
# Absence of stationary one-particle weight without condensation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}


variable {F : ℕ → Spot}

theorem Series.ladder_limit (a : Series t K μ η) (ht : 0 < t)
    (hw : Minimizes t K μ η) (hf : Cheap t K μ η F)
    (hc : 0 < C) (hc' : ∀ n, Pulse.size t K μ η (F n) < C)
    (u : Cell) (b : Bool)
    (hd : Tendsto (fun n => Pulse.dot t K μ η (Pulse.letter u b) (F n)) atTop (𝓝 z)) :
    |z| ≤ √C * √(√(condensate η)) := by
  apply a.lim_trace
  intro L
  let f := liftSite L
  let x (i : ℕ) (j : Site L) :=
    project (a.p i).L (f j) - project (a.p i).L u
  obtain ⟨g,hg,hu,he,hb⟩ := a.array hw hf (Pulse.PatchOp.single u b) hc' hd x
  let v (n : ℕ) (j : Site L) := act (a.p (g n)) (F n) (x (g n) j)
  refine (a.along hg).trace ht f b v hc hu he ?_
  intro j
  apply (hb j).congr
  intro n
  rw [br_re_flip]
  have hh : act (a.p (g n)) (Pulse.letter u b) (x (g n) j) =
      ladder (project (a.p (g n)).L (f j)) b *ᵥ (a.p (g n)).v := by
    simp [act,Pulse.letter,x,shiftMap]
  rw [hh]
  rfl

theorem silent_criterion (hw : Minimizes t K μ η) (ha : Pulse.PatchOp A)
    (h : ∀ (F : ℕ → Spot), Cheap t K μ η F → ∀ y,
      Tendsto (fun n => Pulse.dot t K μ η A (F n)) atTop (𝓝 y) → y = 0) :
    Pulse.Silent t K μ η A := by
  intro F hf
  obtain ⟨C,hc,hb⟩ := hf.bound
  let y n := Pulse.dot t K μ η A (F n)
  let D := √(Pulse.size t K μ η A * (C+1))
  have hh (n) : y n ∈ Set.Icc (-D) D := by
    apply abs_le.mp
    exact abs_le_sqrt ((dot_cs hw ha (hf.patch n)).trans
      (mul_le_mul_of_nonneg_left (by gcongr; exact hb _) (size_nn hw ha)))
  apply tendsto_of_subseq_tendsto
  intro f hF
  obtain ⟨z,_,g,hg,hz⟩ := isCompact_Icc.tendsto_subseq (x := y ∘ f) (fun n => hh (f n))
  have hk : Cheap t K μ η (F ∘ f ∘ g) :=
    ⟨fun _ => hf.patch _,⟨C,hc,fun _ => hb _⟩,hf.vanishes.comp (hF.comp hg.tendsto_atTop)⟩
  rw [h _ hk z hz] at hz
  exact ⟨g,hz⟩

theorem Series.zero_letter (a : Series t K μ η) (ht : 0 < t)
    (hw : Minimizes t K μ η) (hz : condensate η = 0) (u : Cell) (b : Bool) :
    Pulse.Silent t K μ η (Pulse.letter u b) := by
  apply silent_criterion hw (Pulse.PatchOp.single u b)
  intro F hf y hy
  obtain ⟨C,hc,hb⟩ := hf.bound
  have h := a.ladder_limit ht hw hf (by positivity : 0 < C+1)
    (fun n => (hb n).trans_lt (lt_add_one _)) u b hy
  simpa only [hz,sqrt_zero,mul_zero,abs_nonpos_iff] using h

theorem Series.zero_exciter (a : Series t K μ η) (ht : 0 < t)
    (hw : Minimizes t K μ η) (hz : condensate η = 0) (u : Cell) (d : Bool) :
    Pulse.Silent t K μ η (Pulse.exciter d u) := by
  have hh := a.zero_letter ht hw hz u
  cases d
  · exact (hh false).sub (hh true)
  exact (hh false).add (hh true)


end XY.Square.Selection
