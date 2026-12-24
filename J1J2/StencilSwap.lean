module

public import J1J2.StencilCharge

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

def pack (w i j : ℕ) := span w*i+j

theorem span_pos (w : ℕ) : 0 < span w := by unfold span; omega

theorem pack_short {i j : ℕ} (hi : i < span w) (hj : j < span w) : pack w i j < Slots w := by
  refine lt_of_lt_of_le (Nat.add_lt_add_left hj _) ?_
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hi

theorem pack_ray {i j : ℕ} (hj : j < span w) :
    ray w (pack w i j) = ((i:ℤ)-w,(j:ℤ)-w) := by
  simp only [ray,pack,Nat.mul_add_div (span_pos _),Nat.mul_add_mod,
    Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,add_zero]

theorem grid_sum (w : ℕ) (c : ℕ → ℝ) :
    (∑ i : Fin (Slots w), c i.val) =
      ∑ i : Fin (span w), ∑ j : Fin (span w), c (pack w i.val j.val) := by
  let e := finProdFinEquiv (m:=span w) (n:=span w)
  rw [← Equiv.sum_comp e (fun i => c i.val),Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change c (j.val+span w*i.val) = _
  rw [add_comm,pack]

def swap (w : ℕ) (c : Samples) (i : ℕ) :=
  c i + c (pack w (i%span w) (i/span w))

def flipX (w : ℕ) (c : Samples) (i : ℕ) :=
  c i + c (pack w (2*w-i/span w) (i%span w))

def flipY (w : ℕ) (c : Samples) (i : ℕ) :=
  c i + c (pack w (i/span w) (2*w-i%span w))

def gather (w : ℕ) (c : Samples) := flipX w (flipY w (swap w c))

theorem part {i j : ℕ} (hj : j < span w) :
    pack w i j / span w = i ∧ pack w i j % span w = j := by
  simp only [pack,Nat.mul_add_div (span_pos _),Nat.mul_add_mod,
    Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,add_zero,and_self]


theorem weigh_grid (w : ℕ) (c : Samples) (f : Cell → ℝ) :
    weigh w c f = ∑ i : Fin (span w), ∑ j : Fin (span w),
      (c (pack w i.val j.val):ℝ)*f (ray w (pack w i.val j.val)) :=
  grid_sum w (fun i => (c i:ℝ)*f (ray w i))

theorem partX (i j : Fin (span w)) : pack w i.val j.val / span w = i.val := (part j.isLt).1
theorem partY (i j : Fin (span w)) : pack w i.val j.val % span w = j.val := (part j.isLt).2

theorem swap_eq (w : ℕ) (c : Samples) (f : Cell → ℝ) :
    weigh w (swap w c) (mean f) = 2*weigh w c (mean f) := by
  have ha (i j : Fin (span w)) :
      mean f (ray w (pack w i.val j.val)) = mean f (ray w (pack w j.val i.val)) := by
    rw [pack_ray j.isLt,pack_ray i.isLt]
    unfold Harmonic.mean
    ring
  rw [weigh_grid,weigh_grid,two_mul]
  simp only [swap,partX,partY,Int.cast_add,add_mul,sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ha j i]

theorem rev_eq (i : Fin (span w)) :
    (Fin.rev i).val = 2*w-i.val ∧ ((Fin.rev i).val:ℤ)-w = -((i.val:ℤ)-w) := by
  have ht := i.isLt
  rw [Fin.val_rev]
  unfold span at *
  omega

end Stencil
end FrustratedXXZ
