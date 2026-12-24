module

public import J1J2.HarmonicLift

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Harmonic

open Sharp Moment

variable {L : ℕ} {x y u v : ℝ} {d : Cell}

variable {F G : ℝ → ℝ → ℝ}

theorem le_grid (h : Sums F x) (k : Sums G y) (hh : ∀ {L} (p : Site L),
    F (cosP p false) (cosP p true) ≤ G (cosP p false) (cosP p true)) :
    x ≤ y := by
  obtain ⟨a,ha,hb⟩ := h
  obtain ⟨b,hc,hd⟩ := k
  apply le_of_tendsto_of_tendsto ha hc
  filter_upwards with n
  apply le_of_tendsto_of_tendsto (hb n) (hd n)
  filter_upwards with L
  refine div_le_div_of_nonneg_right (sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_right (hh p) ?_) (volume_pos L).le
  rw [← gamma_shear]
  linarith only [lower (gamma_lo (shear p)) n]

theorem unique (h : Sums F x) (k : Sums F y) : x = y :=
  le_antisymm (le_grid h k (fun _ => le_rfl)) (le_grid k h (fun _ => le_rfl))

def cost (d : Cell) := value d 0 0

theorem signal_cost (d : Cell) : Sums (takeGrid (signal d)) (cost d) := by
  simpa only [pow_zero,one_mul,mul_one,cost] using signal_weighs d 0 0

theorem cost_le (d : Cell) : |cost d| ≤ entry 0 0 := by
  have h (F : ℝ → ℝ → ℝ) (x : ℝ) (hh : Sums F x)
      (hf : ∀ {L} (p : Site L), F (cosP p false) (cosP p true) ≤ 1) :
      x ≤ entry 0 0 := by
    apply le_grid hh (mono 0 0)
    intro L p
    simpa only [pow_zero,mul_one] using hf p
  have hs (L : ℕ) (p : Site L) :
      |takeGrid (signal d) (cosP p false) (cosP p true)| ≤ 1 := by
    rw [takeGrid,← gamma_shear,← nu_shear]
    exact signal_bound ..
  rw [abs_le]
  constructor
  · have hn := h _ _ ((signal_cost d).scale (-1))
      (fun {L} p => by linarith only [abs_le.mp (hs L p)])
    linarith only [hn]
  exact h _ _ (signal_cost d) (fun {L} p => (abs_le.mp (hs L p)).2)

def coef (n m : ℕ) := left n (right m entry) 0 0

theorem coef_weighs (n m : ℕ) :
    Sums (fun u v => basis n u * basis m v) (coef n m) := by
  simpa only [pow_zero,one_mul,mul_one,coef] using ((one_weighs.right m).left n) 0 0

theorem coef_le (n m : ℕ) : |coef n m| ≤ entry 0 0 := by
  have hb {L} (s : ℕ) (p : Site L) (a : Bool) : |basis s (cosP p a)| ≤ 1 := by
    rw [cosP_eq,basis_cos]
    exact Real.abs_cos_le_one _
  have hs {L} (p : Site L) : |basis n (cosP p false) * basis m (cosP p true)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb n p false)).trans (hb m p true)
  rw [abs_le]
  have hu : Sums (fun _ _ => 1) (entry 0 0) := by simpa using mono 0 0
  have ha := le_grid ((coef_weighs n m).scale (-1)) hu
    (fun p => by linarith only [abs_le.mp (hs p)])
  exact ⟨by linarith only [ha],le_grid (coef_weighs n m) hu (fun p => (abs_le.mp (hs p)).2)⟩

end TorusFee.Harmonic
end FrustratedXXZ
