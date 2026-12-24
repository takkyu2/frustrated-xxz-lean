module

public import XXZ.RebateTest
public import XXZ.RebateLimit

/-!
# Exact negative-half moments and a dual estimate requiring only a local second moment
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

def below (j : ℕ) (L : ℕ) := avg L (fun x => max 0 (-x)^j)

theorem below_limit (n : ℕ) :
    Tendsto (below (n+1)) atTop (𝓝 (wallis (n+1)^2/2)) := by
  have he := avg_limit (f := fun x => max 0 (-x) ^ (n+1)) (by fun_prop)
  simp only [squareMean,← neg_mul,quarter_plus,abs_neg,intervalIntegral.integral_div,
    intervalIntegral.integral_mul_const,quarter_abs] at he
  unfold below
  simpa only [pow_two] using he

def weight₁ (L : ℕ) := 9/4*below 1 L - 27/16*below 2 L
def weight₂ (L : ℕ) := 9/4*below 2 L - 27/16*below 3 L

theorem sum_test (A B : ℝ) (L : ℕ) :
    (∑ p : Site L, testNeg (gamma p) * (A + B * gamma p)) / volume L =
      A*weight₁ L - B*weight₂ L := by
  have h (x : ℝ) : testNeg x * (A+B*x) =
      A*(9/4*max 0 (-x)^1 - 27/16*max 0 (-x)^2) -
      B*(9/4*max 0 (-x)^2 - 27/16*max 0 (-x)^3) := by
    rcases le_total 0 (-x) with hx|hx
    · rw [testNeg,max_eq_right hx]
      ring
    rw [testNeg,max_eq_left hx]
    ring
  simp only [weight₁,weight₂,below,avg,h,sum_sub_distrib,← mul_sum]
  ring

theorem gamma_lo (p : Site L) : -1 ≤ gamma p := by
  have hl (a : Bool) : -1 ≤ cosP p a := by rw [cosP_eq]; exact Real.neg_one_le_cos _
  unfold gamma
  linarith [hl true,hl false]

theorem lower_dark (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hn : HasCount m ψ) (q : Bool) (r : ℝ) (hD : ∀ i, second (axis q i) (liftCost t K ψ) ψ ≤ D) :
    4*r*(offset q t K (inBox L ψ)*weight₁ L - slope q t K (inBox L ψ)*weight₂ L) -
      r^2*D ≤ dark L (structureFactor q ψ) := by
  let H := liftCost t K ψ
  have he (p : Site L) :
      4*r*(testNeg (gamma p)*(offset q t K (inBox L ψ) + slope q t K (inBox L ψ) * gamma p)) ≤
        max 0 (-gamma p) * structureFactor q ψ p + r^2 * squareMode q H ψ p := by
    rw [← mul_assoc]
    exact (moment_test hl ht hg hn q p _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_right (testNeg_sq (gamma_lo _)) (structure_nonneg ..)) le_rfl)
  have ha : ∑ p, squareMode q H ψ p ≤ volume L * D := by
    rw [square_total]
    simpa only [sum_const,card_univ,nsmul_eq_mul,volume] using
      (sum_le_sum (s:=univ) (fun i _ => hD i))
  have hu := sum_le_sum (s:=univ) fun i _ => he i
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hu
  rw [← sum_test,dark]
  have hv := volume_pos L
  field_simp
  linarith only [hu,mul_le_mul_of_nonneg_left ha (sq_nonneg r)]

end XY.Square.Momentum
