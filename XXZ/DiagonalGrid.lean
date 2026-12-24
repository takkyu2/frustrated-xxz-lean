module

public import XY.Continuum

/-!
# The spectral variable of the square lattice as a product of two independent cosines
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

variable {L : ℕ} {x y z a b s t K : ℝ} {j k n : ℕ}

def avg (L : ℕ) (f : ℝ → ℝ) := (∑ p : Site L, f (gamma p)) / volume L

def shear (p : Site L) : Site L := (p.1+p.2,p.1-p.2)

theorem shear_bijective (h : Odd (L+3)) : Function.Bijective (shear (L := L)) := by
  apply Finite.injective_iff_bijective.mp
  have hc (x y : Coord L) (he : 2*x = 2*y) : x = y := by
    obtain ⟨m,hm⟩ := h
    have hz : (2:Coord L) * (m:Coord L) + 1 = 0 := by
      rw [← Nat.cast_ofNat (R := Coord L) (n := 2),← Nat.cast_mul,← Nat.cast_add_one,← hm]
      exact ZMod.natCast_self _
    linear_combination ((x-y)*hz) - (m:Coord L)*he
  intro u v he
  simp only [shear,Prod.mk.injEq] at he
  apply Prod.ext <;> apply hc
  · linear_combination he.1 + he.2
  · linear_combination he.1 - he.2

theorem gamma_shear (p : Site L) : gamma (shear p) = cosP p false * cosP p true := by
  have ha (a b : Coord L) :
      ZMod.stdAddChar (a-b) = ZMod.stdAddChar a * conj (ZMod.stdAddChar b) := by
    simpa only [tone_axis,component,Bool.false_eq_true,ite_false,Prod.fst_sub] using
      sub_tone ((a,0) : Site L) (b,0) (project L (step false))
  simp only [gamma,shear,cosP,tone_axis,component,ite_false,ite_true,Bool.false_eq_true,
    AddChar.map_add_eq_mul,ha,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def cosGrid (x : ℝ) := cos (2*(π*x))

theorem shear_avg (h : Odd (L+3)) (f : ℝ → ℝ) :
    avg L f = grid2 (L+3) fun x y => f (cosGrid x * cosGrid y) := by
  rw [avg,← (Equiv.ofBijective _ (shear_bijective h)).sum_comp
    (fun p : Site L => f (gamma p)),grid2_sum]
  simp only [Equiv.ofBijective_apply,gamma_shear,cosP_eq,angle_posGrid,component,
    Bool.false_eq_true,ite_false,ite_true,cosGrid]

theorem avg_limit {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun L => avg L f) atTop (𝓝 (squareMean fun x y => f (cosGrid x * cosGrid y))) := by
  have hv := sine_limit (P := ℝ) (fun _ x _ => f x)
    (by fun_prop) (tendsto_const_nhds (x := (0:ℝ))) tendsto_id
  let l (i : ℕ) := 2*i
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun i => by change i ≤ 2*i; omega) tendsto_id
  have hl' := tendsto_atTop_mono (fun i => Nat.le_add_right (l i) 3) hl
  have hh := grid2_limit (P := ℝ) (fun _ x y => f (cosGrid x * cosGrid y))
    (by unfold cosGrid; fun_prop) (tendsto_const_nhds (x := (0:ℝ))) hl'
  have hu : Tendsto (fun i => avg (l i) f) atTop
      (𝓝 (squareMean fun x y => f (cosGrid x * cosGrid y))) := by
    simpa only [fun i => shear_avg (L := l i) ⟨i+1,by unfold l; omega⟩ f] using hh
  rwa [← tendsto_nhds_unique (hv.comp hl) hu]

end Momentum

end XY.Square
