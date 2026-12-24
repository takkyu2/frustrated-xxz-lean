module

public import XXZ.BinConvolution

/-!
# Nonnegative polynomials bounding the truncated infrared multiplier
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

variable {L : ℕ} {x y z a b s t K : ℝ} {j k n : ℕ}

def factor (n : ℕ) (x : ℝ) := ∑ j ∈ range n, bin j * max 0 x ^ j

theorem factor_nonneg (n : ℕ) (x : ℝ) : 0 ≤ factor n x :=
  sum_nonneg fun i _ => mul_nonneg (bin_pos i).le (by positivity)

theorem diag_le (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ j ∈ range n, ∑ i ∈ range (j+1), f i * f (j-i) ≤
      (∑ i ∈ range n, f i)^2 := by
  let T := (range n).sigma (fun i => range (i+1))
  let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2,p.1-p.2)
  have hs : T.image φ ⊆ (range n) ×ˢ (range n) := by
    intro p hp
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hp
    simp only [T,mem_sigma,mem_range] at h
    simp only [φ,mem_product,mem_range]
    omega
  have hi : Set.InjOn φ T := by
    rintro ⟨i,j⟩ h ⟨k,l⟩ h' he
    simp only [φ,Prod.mk.injEq,T,Finset.mem_coe,mem_sigma,mem_range] at h h' he
    obtain ⟨rfl,hh⟩ := he
    rw [show i=k by omega]
  have he := sum_le_sum_of_subset_of_nonneg (f := fun p => f p.1 * f p.2) hs
    (fun _ _ _ => mul_nonneg (hf _) (hf _))
  rw [sum_image hi,sum_product] at he
  rw [sum_sigma',sq,sum_mul]
  simp only [mul_sum]
  exact he

theorem cut_le (n : ℕ) (hx : 0 ≤ x) (h : x ≤ 1) : 1 - x^n ≤ factor n x ^ 2 * (1-x) := by
    have he (j : ℕ) : ∑ i ∈ range (j+1), bin i * x^i * (bin (j-i) * x^(j-i)) = x^j := by
      calc
      _ = splitSum j * x^j := by
        rw [splitSum,sum_mul]
        apply sum_congr rfl
        intro i hi
        have hh := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hh]
      _ = _ := by rw [split_eq,one_mul]
    rw [← geom_sum_mul_neg]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    have hi := diag_le n (fun j => bin j * x^j)
      (fun j => mul_nonneg (bin_pos j).le (pow_nonneg hx _))
    simp only [factor,max_eq_right hx]
    simpa only [he] using hi

def charge (j n : ℕ) (x : ℝ) := max 0 x ^ j * factor n x

theorem sum_limit (hj : 0 < j) (n : ℕ) :
    Tendsto (fun L => avg L (charge j n)) atTop (𝓝 (fee j n)) := by
  have he (L) : avg L (charge j n) =
      ∑ i ∈ range n, bin i * avg L (fun x => max 0 x ^ (i+j)) := by
    simp only [avg,charge,factor,mul_sum,← mul_div_assoc,← sum_div]
    rw [sum_comm]
    exact congrArg (· / volume L) (sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by rw [pow_add]; ring)
  simp only [he,fee,mul_div_assoc]
  apply tendsto_finsetSum
  intro i _
  apply Tendsto.const_mul
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact pos_moment (i+k)

end Momentum

end XY.Square
