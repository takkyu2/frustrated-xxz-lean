module

public import XXZ.AdSeries

/-!
# Summing the expansion in a per-site bound before taking any volume limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X} {a b : ℝ} {d e : ℕ}

theorem Tame.series {m : ℕ → ℝ} {F : ℕ → Op X}
    (hh : HasSum m a) (hf : HasSum F A) (ht : ∀ i, Tame (m i) (F i)) : Tame a A := by
  refine ⟨hh.nonneg (fun i => (ht i).1),?_⟩
  intro T b hb h
  exact (T.hasSum hf).norm_le_of_bounded (hh.mul_right b) fun n => (ht n).2 T b hb h

theorem Budget.geometric (ha : Budget d a A) (hb : Budget d b B)
    (he : 16*d*a ≤ 1) (n : ℕ) :
    Tame (((1/2:ℝ)^n)*(((d:ℝ)+1)*b)) (((n.factorial:ℝ)⁻¹) • ((Pulse.ad A)^n) B) := by
  refine (((ha.terms hb n).tame).real _).mono ?_
  have h := ha.1
  have k := hb.1
  have hu : (n+1:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  have hl : ((n:ℝ)+1)*d + 1 ≤ 2^n * (d+1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) n]
  push_cast
  rw [abs_of_pos (by positivity)]
  have hp : 0 < (n.factorial:ℝ) := by positivity
  calc
    _ ≤ (n.factorial:ℝ)⁻¹ * ((2^n * (d+1))*((4*d*a)^n * (n.factorial:ℝ) * b)) := by
      gcongr
    _ = (2*(4*d*a))^n * (((d:ℝ)+1)*b) := by
      rw [mul_pow 2 (4*d*a) n]
      field_simp
    _ ≤ _ := by gcongr; linarith

theorem Budget.conjugate (ha : Budget d a A) (hb : Budget d b B) (he : 16*d*a ≤ 1) :
    Tame (2*(((d:ℝ)+1)*b)) (exp A * B * exp (-A)) := by
  have h := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_right
    (((d:ℝ)+1)*b)
  norm_num only [show (1-1/2:ℝ)⁻¹ = 2 by norm_num] at h
  exact Tame.series h (by_ad_sum A B) (ha.geometric hb he)

end XY.Square.Pulse
