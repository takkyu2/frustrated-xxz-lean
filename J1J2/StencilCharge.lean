module

public import J1J2.StencilProduct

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

def taps (w r : ℕ) (s : ℝ) (a : Stacks) (k : Fin r) (i : Fin (Count w)) :=
  (a k.val i.val : ℝ)/s

def weigh (w : ℕ) (c : Samples) (f : Cell → ℝ) :=
  ∑ j : Fin (Slots w), (c j.val:ℝ)*f (ray w j.val)

theorem Matches.charge (h : Matches w r width t a b c) (s : ℝ) (f : Cell → ℝ) :
    charge (loc w) (taps w r s a) (taps w r s b) f = weigh w c f / s^2 := by
  have he := pair_real (summand (r:=r) (w:=w) a b) binPos (fun j => f (ray w j.val))
  rw [h.collect_eq] at he
  rw [weigh,← he,Harmonic.charge,Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  dsimp only [Harmonic.amplitude,taps,summand,binPos,displacement]
  rw [ray_at,Int.cast_mul]
  ring

theorem Matches.shell (h : Matches w r width t a b c) (s : ℝ) (f : Cell → ℝ) :
    Harmonic.shell (loc w) (taps w r s a) (taps w r s b) f = weigh w c (mean f) / s^2 :=
  h.charge s (mean f)

def total (w : ℕ) (c : Samples) := foldZ c (Slots w)

theorem weigh_one (w : ℕ) (c : Samples) : weigh w c (fun _ => 1) = total w c := by
  simp only [weigh,total,fold_sum,Int.cast_sum,mul_one]

theorem Matches.mass (h : Matches w r width t a b c) (s : ℝ) :
    Harmonic.mass (taps w r s a) (taps w r s b) = (total w c:ℝ)/s^2 := by
  have he := h.charge s (fun _ => 1)
  rw [weigh_one] at he
  simpa only [Harmonic.charge,Harmonic.mass,mul_one] using he

theorem Matches.positive (h : Matches w r width t a a c) (hw : TI ω) :
    0 ≤ weigh w c (mean (transverseKernel ω)) := by
  have he := h.shell 1 (transverseKernel ω)
  rw [one_pow,div_one] at he
  rw [← he]
  apply ge_of_tendsto (panel_limit _ _ _ (kernel_even (kernel_pos false hw)) (kernel_le false hw))
  filter_upwards with L
  refine div_nonneg (sum_nonneg fun p _ => mul_nonneg (panel_pos _ _ p) ?_) (volume_pos L).le
  exact fejer_pos (kernel_positive (kernel_pos false hw)) p

def minus (b c : Samples) (i : ℕ) := b i - c i

theorem weigh_sub (w : ℕ) (b c : Samples) (f : Cell → ℝ) :
    weigh w (minus b c) f = weigh w b f - weigh w c f := by
  simp only [weigh,minus,Int.cast_sub,sub_mul,sum_sub_distrib]

end Stencil
end FrustratedXXZ
