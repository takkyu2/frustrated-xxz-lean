module

public import XXZ.Coloring
public import XXZ.MaskCost

/-!
# Real sign averaging cancels cross terms exactly at each finite order
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B C : Spot} {G : BulkOp}

variable {ι : Type} [Fintype ι]

def bit (σ : ι → Bool) (i : ι) : ℝ := if σ i then 1 else -1

def signs (c : (L : ℕ) → Site L → ι) (σ : ι → Bool) : Mask :=
  fun L i => bit σ (c L i)

omit [Fintype ι] in
theorem signs_small (c : (L : ℕ) → Site L → ι) (σ : ι → Bool) :
    SmallMask (signs c σ) := by
  intro L i
  simp [signs,bit,apply_ite abs]

omit [Fintype ι] in
theorem bit_sq (σ : ι → Bool) (i : ι) : bit σ i * bit σ i = 1 := by
  unfold bit
  split <;> norm_num

theorem cancel_bit {i j : ι} (hi : i ≠ j) :
    ∑ σ : ι → Bool, bit σ i * bit σ j = 0 := by
  let f (σ : ι → Bool) : ι → Bool := Function.update σ i (!σ i)
  have hf : Function.Involutive f := by
    intro σ
    funext a
    by_cases h : a = i <;> simp [f,h]
  have h : (∑ σ : ι → Bool, bit σ i * bit σ j) =
      ∑ σ : ι → Bool, -(bit σ i * bit σ j) := by
    apply Fintype.sum_equiv hf.toPerm
    intro σ
    change _ = -(bit (f σ) i * bit (f σ) j)
    cases hσ : σ i <;> cases hτ : σ j <;> simp [bit,f,hi.symm,hσ,hτ]
  rw [sum_neg_distrib] at h
  linarith

def coupled (A B : Spot) := A*B - B*A

theorem spread_real (f : Mask) (A : Spot) (L : ℕ) :
    spread f A L = ∑ x, (f L x) • A L x := by simp [spread]

theorem spread_pair (A B : Spot) (f : Mask) (L : ℕ) :
    bracket (spread f A) (spread f B) L =
      ∑ i, ∑ j, (f L i * f L j) • adOp (A L i) (B L j) := by
  rw [bracket_apply,spread_real,spread_real,adOp,sum_mul,mul_sum]
  simp only [mul_sum,sum_mul]
  simp only [smul_mul_assoc,mul_smul_comm,← mul_smul,adOp,smul_sub,sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

def Unmixed (c : (L : ℕ) → Site L → ι) (A B : Spot) :=
  ∀ L i j, c L i = c L j → i ≠ j → Commute (A L i) (B L j)

theorem Unmixed.cancellation {c : (L : ℕ) → Site L → ι} (h : Unmixed c A B) :
    (∑ σ : ι → Bool, bracket (spread (signs c σ) A) (spread (signs c σ) B)) =
      (Fintype.card (ι → Bool):ℝ) • orbit (coupled A B) := by
  funext L
  simp only [Finset.sum_apply,spread_pair,Pi.smul_apply,orbit_eq]
  rw [sum_comm,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_eq_single i]
  · simp only [signs,bit_sq,one_smul,sum_const,card_univ]
    rw [Nat.cast_smul_eq_nsmul]
    rfl
  · intro j _ hj
    by_cases he : c L i = c L j
    · simp [adOp,(h L i j he hj.symm).eq]
    rw [← sum_smul]
    simp only [signs,cancel_bit he,zero_smul]
  simp

end XY.Square.Pulse
