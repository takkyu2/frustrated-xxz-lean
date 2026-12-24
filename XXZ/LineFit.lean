module

public import XXZ.LineWeight

/-!
# Finite sets of normal equations for fitting the resolvent
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


open Jet

variable {s : Lines} {M R ν C ε : ℝ} {p q : Coeff}

theorem residual_test (hν : 0 < ν) (he : 0 < ε)
    (hl : loss s ν p ≤ loss s ν (p + ε • q) + ε^2)
    (hr : loss s ν p ≤ loss s ν (p + (-ε) • q) + ε^2) :
    |drift s ν p q| ≤ ε*(1+slope s ν q)/2 := by
  rw [loss_move hν] at hl hr
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ he <;> linarith only [hl,hr]

def Fit (s : Lines) (ν : ℝ) (p : Coeff) (ε : ℝ) (n : ℕ) :=
  |drift s ν p p| ≤ ε*(1+slope s ν p)/2 ∧
    ∀ k ≤ n, |drift s ν p (Finsupp.single k 1)| ≤ ε*(1+slope s ν (Finsupp.single k 1))/2

theorem approximate {S : ℕ → Lines} {a : Coeff → ℝ} {b : ℝ} (hν : 0 < ν)
    (ha : ∀ p, Tendsto (fun i => loss (S i) ν p) atTop (𝓝 (a p)))
    (hb : ∀ p, b ≤ a p) (hp : a p < b+ε^2/2) (he : 0 < ε) (n : ℕ) :
    ∀ᶠ i in atTop, b-ε^2 ≤ loss (S i) ν p ∧ loss (S i) ν p ≤ b+ε^2 ∧ Fit (S i) ν p ε n := by
  have hv (q : Coeff) : ∀ᶠ i in atTop, b-ε^2/4 < loss (S i) ν q :=
    (ha q).eventually (lt_mem_nhds (by nlinarith [hb q]))
  have hu : ∀ᶠ i in atTop, loss (S i) ν p < b+3*ε^2/4 :=
    (ha p).eventually (gt_mem_nhds (by nlinarith))
  have hf (q : Coeff) : ∀ᶠ i in atTop,
      |drift (S i) ν p q| ≤ ε*(1+slope (S i) ν q)/2 := by
    filter_upwards [hu,hv (p + ε • q),hv (p + (-ε) • q)] with i hi hj hk
    exact residual_test hν he (by linarith) (by linarith)
  have hw : ∀ᶠ i in atTop, ∀ k ∈ Finset.range (n+1),
      |drift (S i) ν p (Finsupp.single k 1)| ≤ ε*(1+slope (S i) ν (Finsupp.single k 1))/2 :=
    (eventually_all_finset _).mpr (fun _ _ => hf _)
  filter_upwards [hv p,hu,hf p,hw] with i hi hj hf' hw'
  exact ⟨by nlinarith,by nlinarith,hf',fun k hk => hw' k (Finset.mem_range.mpr (by omega))⟩

theorem slope_unit (s : Lines) (ν : ℝ) (k : ℕ) :
    slope s ν (Finsupp.single k 1) = s.moment (2*(2*k+1)+1) + ν^2*s.moment (2*(2*k)+1) := by
  simp only [slope,poly_unit,Lines.moment,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pow_succ,pow_mul]
  ring

theorem slope_cap (hc : s.Controlled M R) (k : ℕ) :
    slope s ν (Finsupp.single k 1) ≤
      M*grow R (2*(2*k+1)+1) + ν^2*(M*grow R (2*(2*k)+1)) := by
  rw [slope_unit]
  exact add_le_add (hc _ ⟨_,rfl⟩) (mul_le_mul_of_nonneg_left (hc _ ⟨_,rfl⟩) (sq_nonneg _))

theorem response_cap (hν : 0 < ν) (hc : s.Controlled M R) :
    s.response ν ≤ (ν^2)⁻¹ * (M * grow R 1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc 1 odd_one) (by positivity))
  simp only [Lines.response,Lines.moment,pow_one,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (ν^2)⁻¹]
  exact mul_le_mul_of_nonneg_left (Lines.kernel_times hν (s.gap_nn _)) (s.weight_nn _)

end XY.Square.Dynamic
