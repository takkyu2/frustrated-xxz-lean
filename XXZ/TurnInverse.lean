module

public import XXZ.CellPeak

/-!
# Inversion of the common spin rotation on arbitrary words
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Neel

open CellOrder Finset Matrix

variable {L : ℕ} {t K μ a b c d : ℝ} {ω η ξ : State} {x y : Cell}
  {w v : Word Cell} {z : ℂ}
variable {X : Type} [Fintype X] {m : Table X} {U : Op X}

structure Rotation (a b : ℝ) (U : Op X) : Prop where
  unit : a^2+b^2=1
  gate : IsGate U
  letter : ∀ i c, act U (ladder i c) = changed i c a b
  number : ∀ i, act U (hop i i) = act (turn i a b) (hop i i)

theorem rotation (X : Type) [Fintype X] (h : a^2+b^2=1) : ∃ U : Op X, Rotation a b U := by
  obtain ⟨U,hu,hv,hn⟩ := turns X h
  exact ⟨U,h,hu,hv,hn⟩

theorem Rotation.moment_eq (h : Rotation a b U) (hm : Rep m) (A : Op X) :
    moment (spin a b m) A = moment m (act U A) := by
  conv_rhs => rw [matrix_expansion A]
  simp only [act_sum,act_smul,moment_sum,moment_smul]
  unfold moment
  simp only [spin_eval _ _ hm h.gate h.letter]
  rfl

theorem Rotation.back (h : Rotation a b U) (i : X) (c : Bool) :
    act U (changed i c a (-b)) = ladder i c := by
  have hc : (a:ℂ)^2+(b:ℂ)^2 = 1 := by exact_mod_cast h.unit
  have ho := congrArg (fun z : ℂ => z • (1 : Op X)) hc
  have hu := congrArg (fun z : ℂ => z • ladder i c) (congrArg (·^2) hc)
  simp only [one_pow,one_smul] at ho hu
  rw [changed,act_add,act_sub,act_smul,act_smul,act_smul,act_sub,h.gate.one,two_smul,
    act_add,h.number,turn_number,h.letter,h.letter,changed,changed]
  simp only [Complex.ofReal_neg,Bool.not_not,two_smul]
  cases c <;> simp only [Bool.not_true,Bool.not_false] at hu ⊢ <;>
    linear_combination (norm := module) hu + ((a:ℂ)*b) • ho

theorem Rotation.inverse (h : Rotation a b U) (i : X) (c : Bool) :
    act Uᴴ (ladder i c) = changed i c a (-b) := by
  rw [← h.back i c,← act_comp,h.gate.rev]
  simp [act]

theorem cancel_spin (h : a^2+b^2=1) (hm : m ∈ ensembles X) :
    spin a (-b) (spin a b m) = m := by
  obtain ⟨U,hu⟩ := rotation X h
  funext v
  rw [spin_eval _ _ (ensemble_family (spin_ensemble hm h)) hu.gate.adj hu.inverse,
    hu.moment_eq (ensemble_family hm),← act_comp,show Uᴴ * U = 1 from hu.gate]
  simpa [act] using (show Rep m from ensemble_family hm).word v

theorem reverse_spin (h : a^2+b^2=1) (hw : Local ω) :
    spin a (-b) (spin a b ω) = ω := by
  funext v
  obtain ⟨w,hw'⟩ := local_word (w := v) (Finset.Subset.refl _)
  rw [← hw',spin_relabel]
  simp only [spin_relabel]
  rw [cancel_spin h (hw _ _)]

end Neel

end XY.Square
