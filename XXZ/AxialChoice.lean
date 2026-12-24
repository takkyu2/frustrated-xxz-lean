module

public import XXZ.SpinVector

/-!
# Uniform Néel vector and simultaneous reduction to the real transverse direction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Neel

open CellOrder Finset Matrix

variable {L : ℕ} {t K μ a b c d : ℝ} {ω η ξ : State} {x y : Cell}
  {w v : Word Cell} {z : ℂ}

abbrev Point (t : ℝ) (L : ℕ) := Pure t (2*t) (2*(2*t)) L

theorem horizontal_constant (ht : 0 < t) (h : Point t L ω) (x : Cell) :
    sx ω x = sx ω 0 := congrArg Complex.re (h.constant_b ht (by positivity) x)

theorem vertical_constant (ht : 0 < t) (hl : Even (L+3)) (h : Point t L ω) (x : Cell) :
    sz ω x = sz ω 0 := by
  have hs : (3/5 : ℝ)^2+(4/5)^2 = 1 := by norm_num
  have hh := horizontal_constant ht (pure_turn hl hs h) x
  rw [meridian_x h.min.1.1,meridian_x h.min.1.1,horizontal_constant ht h] at hh
  unfold sine at hh
  linarith

theorem choose_angle (hc : c^2+d^2=1) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ cosine a b = c ∧ sine a b = d := by
  by_cases he : c = -1
  · have hd : d = 0 := by nlinarith
    exact ⟨0,1,by norm_num,by norm_num [he,cosine],by norm_num [hd,sine]⟩
  have hc' : -1 < c := lt_of_le_of_ne (by nlinarith) (Ne.symm he)
  have hp : 0 < (1+c)/2 := by linarith
  let a := Real.sqrt ((1+c)/2)
  have ha : 0 < a := Real.sqrt_pos.mpr hp
  have hu : a^2=(1+c)/2 := Real.sq_sqrt hp.le
  let b := d/(2*a)
  have hv : 2*a*b = d := mul_div_cancel₀ d (by positivity : 2*a ≠ 0)
  have hb : b^2=(1-c)/2 := by
    apply mul_left_cancel₀ (show (2*a)^2 ≠ 0 by positivity)
    rw [← mul_pow,hv,mul_pow,hu]
    linarith
  exact ⟨a,b,by linarith,by unfold cosine; linarith,hv⟩

theorem polar (c d : ℝ) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ sine a b * c + cosine a b * d = 0 ∧
      0 ≤ cosine a b * c - sine a b * d := by
  rcases (show 0 ≤ c^2+d^2 by positivity).eq_or_lt with he|hp
  · exact ⟨1,0,by norm_num,by simp [sine,cosine,show d = 0 by nlinarith],
      by simp [sine,cosine,show c = 0 by nlinarith]⟩
  let r := Real.sqrt (c^2+d^2)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hh : r^2=c^2+d^2 := Real.sq_sqrt hp.le
  obtain ⟨a,b,hs,hc,hd⟩ := choose_angle (c := c/r) (d := -d/r) (by field_simp; nlinarith)
  refine ⟨a,b,hs,?_,?_⟩
  · rw [hc,hd]; ring
  rw [hc,hd]
  field_simp
  nlinarith

theorem fix_azimuth (ω : State) : ∃ z : ℂ, ‖z‖ = 1 ∧ sy (phase z ω) 0 = 0 := by
  obtain ⟨z,hz,he⟩ := Selection.real_phase ω
  refine ⟨z,hz,?_⟩
  have hh := Complex.sq_norm (amplitude (phase z ω))
  rw [Complex.normSq_apply,he,phase_amplitude,norm_mul,hz] at hh
  change (amplitude (phase z ω)).im = 0
  rw [phase_amplitude]
  nlinarith

end Neel

end XY.Square
