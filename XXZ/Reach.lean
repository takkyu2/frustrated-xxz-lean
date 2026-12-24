module

public import XXZ.Growth
public import XXZ.FiniteTest

/-!
# A finite source test from a time-reflection symmetric period
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Ray
variable {X : Type} [Fintype X] {Q : ℂ → Op X} {D : ℂ → ℂ → Op X}
  {P δ R ε : ℝ} {S : Finset ℝ} {f : ℝ → ℝ}

theorem reach (hp : 0 < P) (hq : Differentiable ℂ Q) (he : Endpoints Q P)
    (hc : Continuous (Function.uncurry D)) (hd : ∀ z, Differentiable ℂ (D z))
    (hs : Schedule (fun z (t : ℝ) => D z t) P) (hf : Continuous f)
    {a b : ℝ} (hb : 0 < b)
    (hδ : 0 < δ) (ht : 4*δ*Real.exp P ≤ ε*b)
    (hu : ∀ z : ℂ, ‖z‖ ≤ R → Ceiling (generator Q (D z)) P (a+b*f z.re) δ)
    (hl : ∀ x ∈ S, 0 < x → Near (generator Q (D x)) P (a+b*f x) δ ∧
      Start (generator Q (D x)) (a+b*f x) δ) : Approx f R ε S := by
  have hh := period_upper hp hq he hc hδ (isCompact_closedBall (0:ℂ) R)
    (show Continuous (fun z : ℂ => a + b*f z.re) by fun_prop)
    (fun z hz => hu z (by simpa using hz))
  have hh' : ∀ᶠ n in atTop, ∀ x ∈ S, 0 < x →
      P * (a+b*f x - 4*δ*Real.exp P) ≤ Real.log ‖exactStep (D x) P n‖ := by
    refine (eventually_all_finset S).2 fun x hx => ?_
    by_cases hx' : 0 < x
    · exact (period_lower hp hq he (hd x) hδ (hl x hx hx').1
        (hl x hx hx').2).mono fun _ hi _ => hi
    exact Eventually.of_forall fun _ h => (hx' h).elim
  obtain ⟨n,hn,h₁,h₂⟩ := ((eventually_gt_atTop 0).and (hh.and hh')).exists
  have ht' : 0 < increment P n := div_pos hp (by exact_mod_cast hn)
  obtain ⟨U,hw,heq⟩ := hs.period ht' (times_inc hn P)
  change ∀ z, ‖U z‖ = ‖exactStep (D z) P n‖ at heq
  obtain ⟨F,hF,hB,hE⟩ := hw.shield (by positivity : 0 ≤ (P*b)⁻¹) (-a/b)
  have hv : 2*δ ≤ ε*b := by
    nlinarith [Real.add_one_le_exp P,mul_pos hδ hp]
  refine ⟨F,hF,fun z hz hzr => (hB z hz).trans (Real.exp_le_exp.mpr ?_),?_⟩
  · have h := (Real.log_le_iff_le_exp
      (norm_pos_iff.mpr (hw.good z hz).unit.ne_zero)).mpr (by rw [heq]; exact h₁ z (by simpa using hzr))
    field_simp
    nlinarith only [h,mul_le_mul_of_nonneg_left hv hp.le]
  intro x hx hx'
  simp only [hE x hx',heq,Real.exp_le_exp]
  field_simp
  nlinarith only [h₂ x hx hx',mul_le_mul_of_nonneg_left ht hp.le]

end XY.Square.Pulse
