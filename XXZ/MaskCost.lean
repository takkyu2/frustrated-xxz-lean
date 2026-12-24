module

public import XXZ.PatchDeriv

/-!
# Factorial bounds independent of all sign choices and all colors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B C : Spot} {G : BulkOp}

def SmallMask (f : Mask) := ∀ L x, |f L x| ≤ 1

def Controlled (A : Spot) := ∃ (d : ℕ) (b : ℝ), 0 ≤ b ∧
  ∀ f : Mask, SmallMask f → ∀ L, Budget d b (spread f A L)

theorem Controlled.plus (h : Controlled A) (k : Controlled B) : Controlled (A+B) := by
  obtain ⟨d,b,hb,ha⟩ := h
  obtain ⟨e,c,hc,hk⟩ := k
  refine ⟨max d e,b+c,by positivity,fun f hf L => ?_⟩
  rw [map_add]
  exact (ha f hf L).plus (hk f hf L)

theorem word_control (u : Word Cell) (hu : 0 < u.length) : Controlled (atWord u) :=
  ⟨_,_,by positivity,fun _ hf => word_budget u hu zero_le_one hf⟩

theorem PatchOp.control (h : PatchOp A) : Controlled A := by
  induction h with
  | atom u =>
    by_cases hu : 0 < u.length
    · exact word_control u hu
    have hh : atWord u = atWord [(0,false),(0,true)] + atWord [(0,true),(0,false)] := by
      rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hu)]
      funext L x
      simpa only [atWord,atSite,relabel_cons,relabel_nil,wordOp_cons,wordOp_nil,mul_one,hop,
        Pi.add_apply] using (anti_commute (shiftMap L x 0)).symm
    rw [hh]
    exact (word_control _ (by simp)).plus (word_control _ (by simp))
  | plus _ _ ha hb => exact ha.plus hb
  | scale _ z ha =>
    obtain ⟨d,b,hb,hh⟩ := ha
    refine ⟨d,‖z‖*b,by positivity,fun f hf L => ?_⟩
    rw [map_smul]
    exact (hh _ hf L).scale _

theorem PatchOp.withMask (h : PatchOp A) {f : Mask} (hf : SmallMask f) :
    LocalSum (Pulse.spread f A) := by
  obtain ⟨d,b,_,hh⟩ := h.control
  exact ⟨d,b,hh _ hf⟩

theorem sign_class (hg : LocalSum G) (ha : PatchOp A) :
    ∃ M R : ℝ, 0 ≤ M ∧ 0 < R ∧ ∀ w, Passive G w → ∀ f : Mask, SmallMask f →
      Spectral.Admissible M R (lines G w (spread f A)) := by
  obtain ⟨d,a,hg⟩ := hg
  obtain ⟨e,b,hb,hh⟩ := ha.control
  have ht := (hg 0).1
  refine ⟨pref (max d e) a b,radius (max d e) a,by unfold pref; positivity,
    by unfold radius; positivity,fun w hw f hf => ?_⟩
  exact hw.classifyLines (fun L => (hg L).mono (le_max_left _ _) le_rfl)
    (fun L => (hh f hf L).mono (le_max_right _ _) le_rfl)

end XY.Square.Pulse
