module

public import J1J2.MomentValue

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Moment

open Real

variable {i j n : ℕ}

/-- Predicate expressing that F integrates to x under the iterated limit of observation window size
followed by binomial cutoff degree, in independent cosine coordinates. -/
def Sums (F : ℝ → ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 x) ∧
    ∀ n, Average (fun u w => F u w * poly (2*n) (u*w)) (v n)

variable {F G : ℝ → ℝ → ℝ} {x y : ℝ}

theorem Sums.congr (h : Sums F x) (he : ∀ u v, F u v = G u v) (ht : x=y) : Sums G y := by
  rw [← funext (fun i => funext (he i)),← ht]
  exact h

theorem Sums.scale (h : Sums F x) (c : ℝ) :
    Sums (fun u v => c*F u v) (c*x) := by
  obtain ⟨f,hf,ha⟩ := h
  refine ⟨_,hf.const_mul c,fun n => ?_⟩
  exact ((ha n).scale c).congr (fun _ _ => (mul_assoc ..).symm) rfl

theorem Sums.add (h : Sums F x) (k : Sums G y) :
    Sums (fun u v => F u v + G u v) (x+y) := by
  obtain ⟨f,hf,ha⟩ := h
  obtain ⟨g,hg,hb⟩ := k
  refine ⟨_,hf.add hg,fun n => ?_⟩
  exact ((ha n).add (hb n)).congr (fun _ _ => (add_mul ..).symm) rfl

theorem powers_sum (i j n : ℕ) :
    Average (fun u v => u^i*v^j * poly n (u*v)) (partialSum i j (n+1)) := by
  have h (k : ℕ) := (powers (k+i) (k+j)).scale (bin k)
  induction n with
  | zero =>
    apply (h 0).congr
    · intro u v
      simp [poly_zero]
    simp [partialSum,term]
  | succ n ih =>
    apply (ih.add (h (n+1))).congr
    · intro u v
      rw [poly_succ,pow_add u (n+1) i,pow_add v (n+1) j,mul_pow _ _ (n+1)]
      ring
    rw [partialSum,partialSum,sum_range_succ _ (n+1)]
    rfl

theorem mono (i j : ℕ) : Sums (fun u v => u^i*v^j) (entry i j) := by
  have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun i => show i ≤ 2*i+1 by omega) tendsto_id
  exact ⟨_,(tend i j).comp ht,fun n => powers_sum i j (2*n)⟩

end TorusFee.Moment
end FrustratedXXZ
