module

public import XXZ.Localized

/-!
# Infinitesimal bond probes for arbitrary, possibly non-Hermitian, local operators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Matrix

variable {X U E : Type} [Fintype X] [Fintype U] [Fintype E]
  {t K : ℝ} {ω : State} {f : X ↪ Cell} {G : Graph X E} {v : U ↪ X}

def probe (G : Graph X E) (t K : ℝ) (a b : E → ℝ) :=
  ∑ e, (((2*t*a e:ℝ):ℂ) • (spinX (G.site e) - spinX (G.tip e)) +
    ((K*b e:ℝ):ℂ) • (spinZ (G.site e) + spinZ (G.tip e)))

def bill (t K : ℝ) (a b : E → ℝ) :=
  ∑ e, (t*(a e)^2 + K/2*(b e)^2)

def stimulus (A : Op X) (d r : ℝ) := ((r:ℂ)^2 * d) • (1 : Op X) - (r:ℂ) • A

theorem forcing_scale (G : Graph X E) (t K : ℝ) (a b : E → ℝ) (r : ℝ) :
    forcing G t K (fun e => r*a e) (fun e => r*b e) =
      stimulus (probe G t K a b) (bill t K a b) r := by
  simp only [forcing,stimulus,bill,probe,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_smul,
    Finset.smul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold drive
  push_cast
  module

def wiggle (B : Op X) (r : ℝ) := 1 + (r:ℂ) • B

def variation (H B A : Op X) (d : ℝ) :=
  dissipate H B 0 + ((2*d:ℝ):ℂ) • (1 : Op X) - (2:ℂ) • (Bᴴ*A+A*B)

theorem signs (H B A : Op X) (d r : ℝ) :
    dissipate H (wiggle B r) (stimulus A d r) +
      dissipate H (wiggle B (-r)) (stimulus A d (-r)) =
      ((2*r^2:ℝ):ℂ) • (variation H B A d + ((2*r^2*d:ℝ):ℂ) • (Bᴴ*B)) := by
  simp only [dissipate,variation,wiggle,stimulus,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_ofNat,conjTranspose_add,conjTranspose_one,
    conjTranspose_smul,Complex.star_def,map_neg,Complex.conj_ofReal,
    Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,add_zero]
  module

theorem infinitesimal (H B A : Op X) (d : ℝ)
    (ht : ∀ r, 0 ≤ readout ω f (dissipate H (wiggle B r) (stimulus A d r))) :
    0 ≤ readout ω f (variation H B A d) := by
  let x := readout ω f (variation H B A d)
  let y := readout ω f (Bᴴ*B)
  have he : Tendsto (fun r : ℝ => x + 2*r^2*d*y) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous (fun r : ℝ => x + 2*r^2*d*y) := by fun_prop
    simpa using (h.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp := add_nonneg (ht r) (ht (-r))
  unfold readout at hp
  rw [← Complex.add_re,← moment_add,signs,moment_smul,moment_add,moment_smul,
    Complex.re_ofReal_mul,Complex.add_re,Complex.re_ofReal_mul] at hp
  change 0 < r at hr
  exact nonneg_of_mul_nonneg_right hp (by positivity)

theorem energy_test [Nonempty X] (ht : 0 ≤ t) (hk : 0 ≤ K) (hw : Minimizes t K (2*K) ω)
    (hg : G.Lattice f) (hv : G.Interior v) (B : Op U) (a b : E → ℝ) :
    0 ≤ readout ω f (variation (localH G t K (2*K)) (extendOp v B)
      (probe G t K a b) (bill t K a b)) := by
  apply infinitesimal
  intro r
  have h := test hw hg hv (wiggle B r)
    (allowed ht hk hg (fun e => r*a e) (fun e => r*b e))
  rw [forcing_scale,wiggle,extend_add,extend_one,extend_smul] at h
  exact h

end XY.Square.Instrument
