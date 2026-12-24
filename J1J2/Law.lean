module

public import J1J2.Exchange

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

open CellOrder Neel Pulse.Axis
variable {ω α : State} {t K : ℝ}

theorem top_exists (t : ℝ) : ∃ α, Neel.Top t α := by
  obtain ⟨α,h,hx,_⟩ := Square.M_attained t (2*t) (2*(2*t))
  exact ⟨α,h.1,hx⟩

theorem pure_law (ht : 0 < t) (ha : Neel.Top t α) (hw : Neel.Point t 1 ω) :
    radius t ^ 2 * centeredZ (cellMean 1 ω) +
      Cusp.bonus α * bz (cellMean 1 ω) = radius t ^ 2 * centeredZ α := by
  obtain ⟨a,b,z,hs,hz,rfl⟩ := Neel.mem_orbit.mp ((Neel.orbit_eq ht (by decide) ha).mp hw)
  have hm : mag (ray α a b z) = Neel.sine a b * radius t := by
    apply Corner.read_mag
    intro x
    change sz (ray α a b z) x = _
    rw [vertical_constant ht (by decide) hw x,ray,phase_z hz,meridian_z hs ha.1.1.1,
      (ha.base ht).1,(ha.base ht).2.2,mul_zero,add_zero]
  rw [Cusp.post ht ha hs hz,bragg ht (by positivity) hw,hm,Cusp.floorZ]
  rw [show Neel.cosine a b ^ 2 = 1 - Neel.sine a b ^ 2 from
    eq_sub_of_add_eq (turn_unit_circle hs)]
  ring

def score (t : ℝ) (α : State) (L : ℕ) (ω : State) :=
  radius t ^ 2 * centeredZ (cellMean 1 ω) +
    Cusp.bonus α * checkerWindow (cellMean 1 ω) (Square.square L)

theorem score_cont (t : ℝ) (α : State) (L : ℕ) : Continuous (score t α L) := by
  have hc : Continuous (fun v => checkerWindow v (Square.square L)) := by
    unfold checkerWindow checkerCorr joint corr
    fun_prop
  have he : Continuous centeredZ := by unfold centeredZ pairs joint rho; fun_prop
  exact ((he.comp (continuous_mean 1)).const_mul _).add ((hc.comp (continuous_mean 1)).const_mul _)

theorem centered_mid {u v w : State} (h : Mid w u v) :
    centeredZ w = (centeredZ u + centeredZ v)/2 := by
  rw [← h.eq]
  simp only [centeredZ,pairs,joint,rho,Pi.add_apply,Pi.smul_apply,Complex.smul_re,smul_eq_mul,
    Complex.add_re,Fintype.sum_bool]
  ring

theorem score_mid (t : ℝ) (α : State) (L : ℕ) {u v w : State} (h : Mid w u v) :
    score t α L w = (score t α L u + score t α L v)/2 := by
  rw [score,centered_mid (mean_mid 1 h),checker_mid _ (mean_mid 1 h)]
  unfold score
  ring

/-- The longitudinal rate is affine in the Z Bragg weight on the whole
isotropic minimizing face. Finite-window extremization gives both directions. -/
theorem all_law (ht : 0 < t) (ha : Neel.Top t α) (hb : 0 ≤ Cusp.bonus α)
    (hw : Square.Minimizes t (2*t) (2*(2*t)) ω) :
    radius t ^ 2 * centeredZ ω + Cusp.bonus α * bz ω = radius t ^ 2 * centeredZ α := by
  have hm := periodic_of_min hw 1
  have hc := compact_min t (2*t) (2*(2*t)) 1
  apply le_antisymm
  · have hs := (Instrument.cost_tends (3*Real.sqrt (4*t/(2*t)))).const_mul (Cusp.bonus α)
    have hlim := hs.const_add (radius t ^ 2 * centeredZ α)
    rw [mul_zero,add_zero] at hlim
    apply ge_of_tendsto hlim
    refine Eventually.of_forall fun L => ?_
    obtain ⟨v,hv,hcmp,hpure⟩ := peak hc hm (score_cont t α L) (fun _ _ _ => score_mid t α L)
    have hp : Neel.Point t 1 v := ⟨hv,hpure⟩
    have he := mul_le_mul_of_nonneg_left (Instrument.checker_error ht.le
      (by positivity : 0 < 2*t) hv.2 L) hb
    have hh := mul_le_mul_of_nonneg_left (bz_window hw.1 (Square.square L)
      Finset.univ_nonempty.map) hb
    rw [score,mean_of_ti hw.1,score] at hcmp
    linarith only [hh,hcmp,he,pure_law ht ha hp]
  have hlim := ((bz_limit hw.1).const_mul (Cusp.bonus α)).const_add (radius t ^ 2 * centeredZ ω)
  apply ge_of_tendsto hlim
  refine Eventually.of_forall fun L => ?_
  obtain ⟨v,hv,hcmp,hpure⟩ := peak hc hm (score_cont t α L).neg (by
    intro u v w h
    change -(score t α L w) = (-(score t α L u) + -(score t α L v))/2
    rw [score_mid t α L h]; ring)
  have hp : Neel.Point t 1 v := ⟨hv,hpure⟩
  have hh := mul_le_mul_of_nonneg_left (bz_window hv.2.1 (Square.square L)
    Finset.univ_nonempty.map) hb
  have he : score t α L v ≤ score t α L ω := neg_le_neg_iff.mp hcmp
  rw [score,score,mean_of_ti hw.1] at he
  linarith only [hh,he,pure_law ht ha hp]

end FrustratedXXZ
