module

public import XXZ.RebateMass
public import XXZ.RebateCut

/-!
# Pointwise first-moment test and a second-moment penalty
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

def liftCost (t K : ℝ) (ψ : Wave (Site L)) :=
  shifted t K (2*K) (energy t K (2*K) L ψ) L

theorem trial_lower (hg : Ground t K (2*K) L ψ) (q : Bool) (u : Site L → ℝ) (x r : ℝ) :
    r*x*first q t K ψ u ≤
      x^2*value q ψ u + r^2*second (sample q u) (liftCost t K ψ) ψ := by
  let v := sample q u *ᵥ ψ
  let w := liftCost t K ψ *ᵥ v
  have hv := mass_nonneg ((x:ℂ) • v - (r:ℂ) • w)
  rw [← Complex.ofReal_re (mass _),← br_self,br_sub,sub_br,sub_br,
    smul_br,smul_br,smul_br,smul_br,br_smul,br_smul,br_smul,br_smul,
    br_self,br_self] at hv
  simp only [Complex.conj_ofReal,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re,
    br_re_flip w v] at hv
  rw [first,osc_shift hg (sample_adj _ _),two_mul,Complex.add_re]
  change r*x*((br v w).re + (br v w).re) ≤ x^2 * mass v + r^2 * mass w
  linarith only [hv]

theorem moment_test (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hn : HasCount m ψ) (q : Bool) (p : Site L) (x r : ℝ) :
    4*r*x*(offset q t K (inBox L ψ) + slope q t K (inBox L ψ) * gamma p) ≤
      x^2 * structureFactor q ψ p + r^2 * squareMode q (liftCost t K ψ) ψ p := by
  have hb := add_le_add (trial_lower hg q (cosWave p) x r) (trial_lower hg q (sinWave p) x r)
  rw [← mul_add,first_sum hl ht hg hn] at hb
  rw [structureFactor,squareMode,← mul_div_assoc,← mul_div_assoc,← add_div,
    le_div_iff₀ (volume_pos L)]
  linarith only [hb]

def testNeg (x : ℝ) := max 0 (-x) * (9/4 - 27/16 * max 0 (-x))

theorem testNeg_sq (hx : -1 ≤ x) : testNeg x ^ 2 ≤ max 0 (-x) := by
  let a := max 0 (-x)
  have hn : 0 ≤ a := le_max_left ..
  have hu : a ≤ 1 := max_le zero_le_one (by linarith)
  unfold testNeg
  change (a*(9/4-27/16*a))^2 ≤ a
  linarith only [mul_nonneg (mul_nonneg hn (sq_nonneg (4-9*a)))
    (show 0 ≤ 16-9*a by linarith)]

end XY.Square.Momentum
