module

public import XXZ.ChordDisk
public import XXZ.Reach

/-!
# Finite-period tests after mapping the half plane into the unit disk
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

open Ray

namespace Port


open Disk Upper

variable {X : Type} [Fintype X] {P t δ ε : ℝ} {S : Finset ℝ} {f : ℝ → ℝ}
  {Q : ℂ → Op X} {D : ℂ → ℂ → Op X}

def disc := {z : ℂ | ‖z‖ ≤ 1}

theorem bent_period {B : ℂ → ℝ → Op X} {n : ℕ}
    (h : Schedule B P disc) (ht : 0 < t) (he : n*t = P) :
    ∃ U : ℂ → Op X, Period U ∧ ∀ z, ‖U z‖ = ‖mesh (B (turn z)) t n‖ :=
  h.transformed ht he turn_diff (fun _ hz => turn_small hz) (fun x => ⟨_,turn_real x⟩)

def CheckAt (f : ℝ → ℝ) (ε : ℝ) (S : Finset ℝ) :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F right ∧
    (∀ z ∈ right, ‖F z‖ ≤ Real.exp (f (turn z).re + ε)) ∧
    ∀ x ∈ S, 0 < x → Real.exp (f (turnR x) - ε) ≤ ‖F x‖

theorem reach (hp : 0 < P) (hq : Differentiable ℂ Q) (he : Endpoints Q P)
    (hc : Continuous (Function.uncurry D)) (hd : ∀ z, Differentiable ℂ (D z))
    (hs : Schedule (fun z (t : ℝ) => D z t) P disc) (hf : Continuous f)
    {a b : ℝ} (hb : 0 < b)
    (hδ : 0 < δ) (ht : 4*δ*Real.exp P ≤ ε*b)
    (hu : ∀ z : ℂ, ‖z‖ ≤ 1 → Ceiling (generator Q (D z)) P (a+b*f z.re) δ)
    (hl : ∀ x ∈ S, 0 < x → Near (generator Q (D (turnR x))) P (a+b*f (turnR x)) δ ∧
      Start (generator Q (D (turnR x))) (a+b*f (turnR x)) δ) : CheckAt f ε S := by
  have hh := period_upper hp hq he hc hδ (isCompact_closedBall (0:ℂ) 1)
    (show Continuous (fun z : ℂ => a + b*f z.re) by fun_prop)
    (fun z hz => hu z (by simpa using hz))
  have hh' : ∀ᶠ n in atTop, ∀ x ∈ S, 0 < x →
      P * (a+b*f (turnR x) - 4*δ*Real.exp P) ≤ Real.log ‖exactStep (D (turnR x)) P n‖ := by
    refine (eventually_all_finset S).2 fun x hx => ?_
    by_cases hx' : 0 < x
    · exact (period_lower hp hq he (hd (turnR x)) hδ (hl x hx hx').1
        (hl x hx hx').2).mono fun _ hi _ => hi
    exact Eventually.of_forall fun _ h => (hx' h).elim
  obtain ⟨n,hn,h₁,h₂⟩ := ((eventually_gt_atTop 0).and (hh.and hh')).exists
  have ht' : 0 < increment P n := div_pos hp (by exact_mod_cast hn)
  obtain ⟨U,hw,heq⟩ := bent_period hs ht' (times_inc hn P)
  change ∀ z, ‖U z‖ = ‖exactStep (D (turn z)) P n‖ at heq
  obtain ⟨F,hF,hB,hE⟩ := hw.shield (by positivity : 0 ≤ (P*b)⁻¹) (-a/b)
  have hv : 2*δ ≤ ε*b := by
    nlinarith [Real.add_one_le_exp P,mul_pos hδ hp]
  refine ⟨F,hF,fun z hz => (hB z hz).trans (Real.exp_le_exp.mpr ?_),?_⟩
  · have h := (Real.log_le_iff_le_exp
      (norm_pos_iff.mpr (hw.good z hz).unit.ne_zero)).mpr (by rw [heq]; exact h₁ (turn z) (by simpa using turn_small hz))
    field_simp
    nlinarith only [h,mul_le_mul_of_nonneg_left hv hp.le]
  intro x hx hx'
  simp only [hE x hx',heq,turn_real,Real.exp_le_exp]
  field_simp
  nlinarith only [h₂ x hx hx',mul_le_mul_of_nonneg_left ht hp.le]

end Port

end XY.Square.Pulse
