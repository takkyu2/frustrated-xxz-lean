module

public import XXZ.BathGraft

/-!
# The optimal choice of a physical bond or two capped boundary terms
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X} {B : Frame}

def score (B : Frame) (ψ : Wave X) (i k j l : X) :=
  max (base B ψ i j) (graft B ψ i l + graft B ψ j k)

def rate (f : Bool) (B : Frame) (ψ : Wave X) (i k j l : X) :=
  if f then score B ψ i k j l else base B ψ i j

theorem score_symm (B : Frame) (ψ : Wave X) (i k j l : X) :
    score B ψ i k j l = score B ψ j l i k := by rw [score,score,base_comm B ψ i j,add_comm]

theorem rate_symm (f : Bool) (B : Frame) (ψ : Wave X) (i k j l : X) :
    rate f B ψ i k j l = rate f B ψ j l i k := by rw [rate,rate,score_symm,base_comm B ψ i j]

theorem ahead (f : Bool) (B : Frame) (ψ : Wave X) (i k j l : X) :
    base B ψ i j ≤ rate f B ψ i k j l := by unfold rate score; split <;> simp

theorem after (d : Partition X I) (p q : I) (f : Bool) (B : Frame) (ψ : Wave X) :
    2 * score B ψ (d.l p) (d.l q) (d.r p) (d.r q) ≤
      rate f B (d.front ψ) (d.l p) (d.l q) (d.r p) (d.r q) +
      rate f B (d.back ψ) (d.l p) (d.l q) (d.r p) (d.r q) := by
  apply le_trans _ (add_le_add (ahead ..) (ahead ..))
  rw [score,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),max_le_iff,mul_add]
  exact ⟨joined d p B ψ,add_le_add (graft_l d p q B ψ) (graft_r d p q B ψ)⟩

theorem carried (f : Bool) (B : Frame) (d : Partition X I) (ψ : Wave X) (p q s z : I) :
    rate f B (d.front ψ) (d.l p) (d.l q) (d.l s) (d.l z) +
    rate f B (d.front ψ) (d.r p) (d.r q) (d.r s) (d.r z) +
    rate f B (d.back ψ) (d.l p) (d.l q) (d.l s) (d.l z) +
    rate f B (d.back ψ) (d.r p) (d.r q) (d.r s) (d.r z) =
    2 * (rate f B ψ (d.l p) (d.l q) (d.l s) (d.l z) +
      rate f B ψ (d.r p) (d.r q) (d.r s) (d.r z)) := by
  simp only [rate,score,base,graft,due,front_l,front_r,back_l,back_r,
    (front_pt d _ _ ψ).1,(front_pt d _ _ ψ).2,(back_pt d _ _ ψ).1,(back_pt d _ _ ψ).2]
  ring

end XY.Square.Bath
