module

public import J1J2.StencilSwap

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Stencil

open TorusFee TorusFee.Harmonic

variable {r n m w : ℕ} {B t : ℤ}

variable {width : ℕ} {a b : Stacks} {c : Samples} {s : ℝ} {ω : State}


variable {f : Cell → ℝ}

theorem reversedSum {s : ℕ} (g : Fin s → ℝ) :
    (∑ i, g (Fin.rev i)) = ∑ i, g i :=
  Equiv.sum_comp (⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ : Fin s ≃ Fin s) g

theorem flipX_eq (w : ℕ) (c : Samples) (hf : ∀ x, f (-x) = f x) :
    weigh w (flipX w c) (mean f) = 2*weigh w c (mean f) := by
  have hn (i j : ℤ) : f (-i,-j) = f (i,j) := hf (i,j)
  have ha (i j : Fin (span w)) :
      mean f (ray w (pack w i.val j.val)) = mean f (ray w (pack w (Fin.rev i).val j.val)) := by
    rw [pack_ray j.isLt,pack_ray j.isLt,(rev_eq i).2]
    generalize (i.val:ℤ)-w = a
    generalize (j.val:ℤ)-w = b
    have ht := hn a (-b)
    rw [neg_neg] at ht
    simp only [Harmonic.mean,neg_neg,hn,ht]
    ring
  rw [weigh_grid,weigh_grid,two_mul]
  simp only [flipX,partX,partY,Int.cast_add,add_mul,sum_add_distrib]
  congr 1
  conv_rhs => rw [← reversedSum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ha i j,(rev_eq i).1]

theorem flipY_eq (w : ℕ) (c : Samples) (hf : ∀ x, f (-x) = f x) :
    weigh w (flipY w c) (mean f) = 2*weigh w c (mean f) := by
  have hn (i j : ℤ) : f (-i,-j) = f (i,j) := hf (i,j)
  have ha (i j : Fin (span w)) :
      mean f (ray w (pack w i.val j.val)) = mean f (ray w (pack w i.val (Fin.rev j).val)) := by
    rw [pack_ray j.isLt,pack_ray (Fin.rev j).isLt,(rev_eq j).2]
    generalize (i.val:ℤ)-w = a
    generalize (j.val:ℤ)-w = b
    have ht := hn b (-a)
    rw [neg_neg] at ht
    simp only [Harmonic.mean,neg_neg,hn,ht]
    ring
  rw [weigh_grid,weigh_grid,two_mul]
  simp only [flipY,partX,partY,Int.cast_add,add_mul,sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← reversedSum]
  exact sum_congr rfl fun j _ => by rw [ha i j,(rev_eq j).1]

def loss (w : ℕ) (c : Samples) := foldZ (fun i => |gather w c i|) (Slots w)

theorem deviation (w : ℕ) (c : Samples) (hf : ∀ x, f (-x) = f x)
    (hc : ∀ x, |f x| ≤ 1/4) :
    |weigh w c (mean f)| ≤ (loss w c:ℝ)/32 := by
  have he : weigh w (gather w c) (mean f) = 8*weigh w c (mean f) := by
    rw [gather,flipX_eq _ _ hf,flipY_eq _ _ hf,swap_eq]
    ring
  have ht (d : Cell) : |mean f d| ≤ 1/4 := by
    unfold Harmonic.mean
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (hc d),abs_le.mp (hc (d.1,-d.2)),
      abs_le.mp (hc (d.2,d.1)),abs_le.mp (hc (d.2,-d.1))]
  rw [le_div_iff₀ (by norm_num),show (32:ℝ) = 8*4 by norm_num,← mul_assoc,
    mul_comm _ 8,← abs_of_pos (by norm_num : (0:ℝ)<8),← abs_mul,← he,weigh,
    loss,fold_sum,Int.cast_sum]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by norm_num))
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Int.cast_abs,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (ht (ray w i.val)) (abs_nonneg (gather w c i.val:ℝ))]

end Stencil
end FrustratedXXZ
