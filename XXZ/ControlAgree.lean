module

public import XXZ.RaySandwich

/-!
# From the conditional quadratic bound to neutral uniqueness throughout the easy plane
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

theorem Control.residue_zero (h : Control t K μ c) (ht : 0 < t) (hk : |K| < 2*t)
    (hc : 0 ≤ c) (x : Cell) (b d : Bool) (hw : Minimizes t K μ ω) :
    residue t K μ (diff d x (x+step b)) ω = 0 := by
  let y := x + step b
  obtain ⟨v,hv,hb⟩ := raise_residue (diff_drive d x y) 0 hw
  obtain ⟨u,hu,he,_⟩ := aligned_choice ht hv
  have hn := diff_residue hv.1 hu.minimum he x y
  have hs : residue t K μ (diff false x y) u = 0 :=
    ((hu.skew ht x).sub (hu.skew ht y)).residue_eq hu.minimum (diff_drive false x y)
  have hh : residue t K μ (diff true x y) u ≤ 0 := by
    rw [← h.vanish ht hk hc x hu]
    exact single_le_sum (fun j _ => (residue_bounds hu.minimum (diff_drive true x (x+step j)).patch).1)
      (mem_univ b)
  apply le_antisymm _ (residue_bounds hw (diff_drive d x y).patch).1
  have h1 := (residue_bounds hv.1 (diff_drive true x y).patch).1
  have h2 := (residue_bounds hv.1 (diff_drive false x y).patch).1
  change residue _ _ _ (diff d x y) _ ≤ _
  cases d <;> linarith only [hn,hs,hh,h1,h2,hb]

theorem Control.noGrad (h : Control t K μ c) (ht : 0 < t) (hk : |K| < 2*t)
    (hc : 0 ≤ c) : NoGrad t K μ := by
  intro ω hw d x y
  let f (i : Cell) := Silent t K μ ω (exciter d i - exciter d 0)
  have he (a i) : f (i+step a) = f i := by
    apply propext
    have hh : Silent t K μ ω (exciter d i - exciter d (i+step a)) :=
      (silent_iff hw (diff_drive d i (i+step a))).mpr (h.residue_zero ht hk hc i a d hw)
    exact ⟨fun hi => by
      unfold f at *
      simpa only [sub_add_sub_cancel] using hh.add hi,
      fun hi => by
        unfold f at *
        simpa only [sub_sub_sub_cancel_left] using hi.sub hh⟩
  have hu (i : Cell) : f i := by
    rw [constant_of_steps f he i]
    simp [f,Silent.zero]
  have hh := (hu x).sub (hu y)
  simpa only [sub_sub_sub_cancel_right] using hh

theorem Control.agree (h : Control t K μ c) (ht : 0 < t) (hk : |K| < 2*t)
    (hc : 0 ≤ c) : Agree t K μ :=
  (h.noGrad ht hk hc).agree ht hk


end XY.Square.Pulse
