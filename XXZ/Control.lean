module

public import XXZ.ResPeak

/-!
# Propagation of a stationary bound from aligned states to the entire minimizing face
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r R ε : ℝ}

variable {d : Bool}

variable {C : Spot}

variable {η ξ : State} {x y : Cell}

open Selection

def Control (t K μ c : ℝ) :=
  ∀ η, AlignedState t K μ η → ∀ (x : Cell) (b : Bool),
    residue t K μ (diff true x (x+step b)) η ≤ c*(M t K μ - transverse η)

theorem Control.all (h : Control t K μ c) (ht : 0 < t) (hc : 0 ≤ c)
    (hw : Minimizes t K μ ω) (x : Cell) (b : Bool) :
    residue t K μ (diff false x (x+step b)) ω ≤ c*(M t K μ - ordinate ω) := by
  let y := x+step b
  obtain ⟨v,hv,hb⟩ := raise_residue (diff_drive false x y) c hw
  obtain ⟨u,hu,he,ha⟩ := aligned_choice ht hv
  have hn := diff_residue hv.1 hu.minimum he x y
  have hs : residue t K μ (diff false x y) u = 0 :=
    ((hu.skew ht x).sub (hu.skew ht y)).residue_eq hu.minimum (diff_drive false x y)
  have hy : ordinate v ≤ transverse u := by
    rw [transverse_eq hu.minimum.1.1,ha]
    exact ord_norm hv.1
  have hd : residue t K μ (diff true x y) u ≤ c*(M t K μ - transverse u) := h u hu x b
  change residue _ _ _ (diff false x y) _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hy hc,hb,hn,hs,hd,
    (residue_bounds hv.1 (diff_drive true x y).patch).1]

def turnY (η : State) : State := phase (-Complex.I) η

theorem turn_min (h : Minimizes t K μ η) : Minimizes t K μ (turnY η) :=
  h.phase (by simp)

theorem turn_ord (h : Minimizes t K μ η) : ordinate (turnY η) = transverse η := by
  rw [ordinate_eq (turn_min h).1.1,transverse_eq h.1.1,turnY,phase_amplitude]
  simp

theorem turn_silent (h : AlignedState t K μ η) (ht : 0 < t) (x : Cell) :
    Silent t K μ (turnY η) (exciter true x) := by
  have he : phase Complex.I (turnY η) = η := by
    have hh := rotate_inv (fun _ : Cell => -Complex.I) (fun _ => by simp) η
    simpa [turnY,phase] using hh
  apply Silent.from_phase (turn_min h.minimum) Complex.norm_I
    (A := exciter false x)
  · rw [he]; exact h.skew ht x
  simpa [factor,wordPhase,exciter,smul_add,sub_eq_add_neg] using
    (Turns.single Complex.I x false).sub (Turns.single Complex.I x true)

theorem turn_weight (h : AlignedState t K μ η) (ht : 0 < t) (x y : Cell) :
    residue t K μ (diff false x y) (turnY η) = residue t K μ (diff true x y) η := by
  have hu := diff_residue (turn_min h.minimum) h.minimum
    (fun w hw => phase_neutral (by simp : ‖-Complex.I‖ = 1) η w hw) x y
  unfold diff at hu
  rw [((turn_silent h ht x).sub (turn_silent h ht y)).residue_eq
    (turn_min h.minimum) (diff_drive true x y),zero_add,
    ((h.skew ht x).sub (h.skew ht y)).residue_eq h.minimum (diff_drive false x y),add_zero] at hu
  exact hu

theorem aligned_max (ht : 0 < t) (K μ : ℝ) :
    ∃ η, AlignedState t K μ η ∧ transverse η = M t K μ := by
  obtain ⟨ω,hw,he,_⟩ := M_attained t K μ
  obtain ⟨η,hη,_,hh⟩ := aligned_choice ht hw
  refine ⟨η,hη,le_antisymm hη.minimum.le_M (he.ge.trans ?_)⟩
  rw [transverse_eq hη.minimum.1.1,hh,transverse_eq hw.1.1.1]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)


end XY.Square.Pulse
