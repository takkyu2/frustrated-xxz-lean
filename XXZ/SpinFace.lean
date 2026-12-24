module

public import XXZ.GaugeOrbit

/-!
# Conservation of periodic minimality and extremality under spin rotations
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

theorem mean_cost (ω : State) (L : ℕ) (e : Bool) :
    cost (cellMean L ω) 0 (step e) =
      block L (fun i => cost ω (liftSite L i) (liftSite L i+step e)) := by
  simp only [cost,joint,corr,mean_word,atPos,block,Shifts.word,plane,relabel,
    List.map_cons,List.map_nil,add_zero,Complex.re_sum,Complex.smul_re,smul_eq_mul,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem energy_cost (t : ℝ) (h : TI ω) :
    densityEnergy t (2*t) (2*(2*t)) ω = t/2 * ∑ e, cost ω 0 (step e) := by
  have he (x : Cell) : (corr ω x x).re = rho ω := diag_pair h x
  simp only [densityEnergy,cost,pairs,he,Fintype.sum_bool]
  ring

theorem min_turn (hl : Even (L+3)) (hs : a^2+b^2=1)
    (h : PeriodicMin t (2*t) (2*(2*t)) L ω) :
    PeriodicMin t (2*t) (2*(2*t)) L (meridian a b ω) := by
  have hp := meridian_period hl hs h.1
  refine ⟨hp,min_iff.mpr ⟨mean_ti hp,?_⟩⟩
  rw [← h.2.pressure,energy_cost _ (mean_ti hp),energy_cost _ h.2.1]
  simp only [mean_cost,meridian_cost hs h.1.1]

theorem pure_turn (hl : Even (L+3)) (hs : a^2+b^2=1)
    (h : Pure t (2*t) (2*(2*t)) L ω) : Pure t (2*t) (2*(2*t)) L (meridian a b ω) := by
  refine ⟨min_turn hl hs h.min,?_⟩
  intro u hu v hv hm
  have hi : a^2+(-b)^2=1 := by simpa using hs
  have hx := meridian_mid a (-b) hm
  rw [meridian_inverse hs h.min.1.1] at hx
  have he := congrArg (meridian a (- -b))
    (h.2 _ (min_turn hl hi hu) _ (min_turn hl hi hv) hx)
  rwa [meridian_inverse hi hu.1.1,meridian_inverse hi hv.1.1] at he

theorem rotation_mean (z : ℂ) (L : ℕ) (ω : State) :
    cellMean L (phase z ω) = phase z (cellMean L ω) := by
  funext w
  have he (x : Cell) : wordPhase (fun _ => z) (plane.word x w) = wordPhase (fun _ => z) w :=
    phase_relabel _ _ _
  simp only [phase,rotate,mean_word,atPos,block,he,Complex.real_smul,mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm ..)

theorem min_phase (hz : ‖z‖ = 1) (h : PeriodicMin t K μ L ω) :
    PeriodicMin t K μ L (phase z ω) := by
  refine ⟨Stationary.rotate (S := stride L) h.1 (q := fun _ => z) (fun _ => hz)
    (fun _ _ => rfl),?_⟩
  rw [rotation_mean]
  exact h.2.phase hz

theorem pure_phase (hz : ‖z‖ = 1) (h : Pure t K μ L ω) : Pure t K μ L (phase z ω) := by
  have he := h.ergodic.rotate (q := fun _ => z) (fun _ => hz) (fun _ _ => rfl)
  exact ⟨min_phase hz h.min,fun u hu v hv => he.2 u v hu.1 hv.1⟩

end Neel

end XY.Square
