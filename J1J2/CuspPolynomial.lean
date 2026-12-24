module

public import J1J2.CuspDrift

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace CuspBound

open Cusp Time Expansion Selection Pulse.Iso Neel
open scoped ComplexOrder


namespace Taylor

variable {c : Weights} {D y : ℝ} {F : ℝ → State} {w : Word Cell}

def generator (c : Weights) : State →L[ℝ] State := -(Dynamic.layered c).restrictScalars ℝ

def series (c : Weights) (ω : State) (n : ℕ) (t : ℝ) : State :=
  ∑ i ∈ range n, (t^i / (i.factorial:ℝ)) • (generator c)^[i] ω

theorem origin (c : Weights) (ω : State) (n : ℕ) : series c ω (n+1) 0 = ω := by
  simp [series,sum_range_succ']

theorem slope_term (i : ℕ) (y : ℝ) :
    HasDerivAt (fun x : ℝ => x^(i+1) / ((i+1).factorial:ℝ))
      (y^i / (i.factorial:ℝ)) y := by
  convert (((hasDerivAt_id' y).pow (i+1)).div_const ((i+1).factorial:ℝ)) using 1
  rw [Nat.factorial_succ,Nat.add_sub_cancel]
  push_cast
  field_simp

theorem poly (c : Weights) (ω : State) (w : Word Cell) (y : ℝ) (n : ℕ) :
    HasDerivAt (fun t => series c ω (n+1) t w)
      (-Expansion.layer c (series c ω n y) w) y := by
  change HasDerivAt _ (generator c (series c ω n y) w) _
  induction n with
  | zero =>
    have he (t : ℝ) : series c ω 1 t w = ω w := by simp [series]
    simp only [he]
    rw [show series c ω 0 y = 0 by simp [series],map_zero, Pi.zero_apply]
    exact hasDerivAt_const y (ω w)
  | succ n ih =>
    have step (m) (t : ℝ) : series c ω (m+1) t = series c ω m t +
        (t^m / (m.factorial:ℝ)) • (generator c)^[m] ω := by
      simp only [series,sum_range_succ]
    simp only [step (n+1),Pi.add_apply,Pi.smul_apply]
    rw [step n,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
      ← Function.iterate_succ_apply' (generator c) n ω]
    exact ih.add ((slope_term n y).smul_const _)

end Taylor

end CuspBound
end FrustratedXXZ
