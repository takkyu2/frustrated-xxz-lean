module

public import J1J2.SeamDefect

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

open XY.Square XY.Square.Neel

open Trial.Double

open Letter

open Lane

namespace Digits

variable {n : ℕ} {d : Digits n}


variable {E R : ℕ}

def shrink (E : ℕ) : ℝ := 1-1/(E:ℝ)

theorem shrink_ok (he : 0 < E) : (shrink E)^2 * (1+1/(E:ℝ)) ≤ 1 := by
  have h : 1 ≤ (E:ℝ) := by exact_mod_cast he
  have ha : 0 ≤ 1/(E:ℝ) := by positivity
  have hb : 1/(E:ℝ) ≤ 1 := (div_le_iff₀ (by positivity : 0 < (E:ℝ))).mpr (by simpa)
  unfold shrink
  nlinarith only [ha,mul_le_mul_of_nonneg_right hb (sq_nonneg (1/(E:ℝ)))]

theorem Good.repair (hd : d.Good) (hl : d.limits E R) :
    Strip.Check d.amps (diagonal d.prob) d.prob (fun _ => 1/(R:ℝ))
      (1/(E:ℝ)) (1/(E:ℝ)) (shrink E) := by
  simp only [limits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hl
  obtain ⟨⟨⟨he,hr⟩,hu⟩,hb⟩ := hl
  have hs : (0:ℝ) < d.scale := by exact_mod_cast hd.pos
  have ht : (0:ℝ) < E := by exact_mod_cast he
  have hz : (0:ℝ) < R := by exact_mod_cast hr
  have hlim (i : Fin n) := from_whole hb i.isLt
  simp only [budget,Bool.and_eq_true,decide_eq_true_eq] at hlim
  refine ⟨hd.input,?_,hd.unit hu,fun _ => by positivity,?_,?_,?_,by positivity,
    shrink_ok he,shrink_ok he,(div_le_iff₀ ht).mpr ?_⟩
  · simpa [Matrix.trace] using hd.unit hu
  · intro i
    have h₁ : (d.scale:ℝ) ≤ d.mass i.val * (R:ℝ)^2 := by exact_mod_cast (hlim i).1.1
    rw [prob,div_pow,one_pow,div_le_div_iff₀ (by positivity) hs,one_mul]
    exact h₁
  · intro i
    have h₁ : (total (d.gap i) n:ℝ) * (E:ℝ) ≤ (d.scale:ℝ)^2 := by exact_mod_cast (hlim i).1.2
    rw [total_eq] at h₁
    simp only [hd.gap,← Finset.mul_sum] at h₁
    apply (le_div_iff₀ ht).mpr
    rw [mul_assoc] at h₁
    exact le_of_mul_le_mul_left (by simpa using h₁ :
      (d.scale:ℝ)^2 * _ ≤ (d.scale:ℝ)^2 * 1) (by positivity)
  · intro i
    have h₁ : (total (d.flowGap i) n:ℝ) * ((E:ℝ)*(R:ℝ)^2) ≤ (d.scale:ℝ)^3 :=
      by exact_mod_cast (hlim i).2
    rw [total_eq] at h₁
    simp only [hd.flowGap,← Finset.mul_sum] at h₁
    rw [mul_assoc] at h₁
    have he' := le_of_mul_le_mul_left (h₁.trans_eq (mul_one _).symm) (by positivity : (0:ℝ) < (d.scale:ℝ)^3)
    rw [← Finset.sum_div,one_div,← _root_.mul_inv_rev,div_inv_eq_mul,le_div_iff₀ ht]
    convert he' using 1
    ring
  · rw [one_mul]
    exact_mod_cast he

end Digits

end Seam

end FrustratedXXZ
