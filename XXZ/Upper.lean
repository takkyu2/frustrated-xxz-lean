module

public import Mathlib.Topology.Semicontinuity.Basic
public import XXZ.Vacuum

/-!
# Varying all three couplings and separating ordered fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

theorem energy_continuous :
    Continuous (fun p : Parameters × State =>
      densityEnergy p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  unfold densityEnergy corr rho pairs joint
  fun_prop

theorem min_limit {ι : Type} {l : Filter ι} [l.NeBot] {v : ι → State} {z : ι → Parameters}
    {p : Parameters} {ω : State} (hz : Tendsto z l (𝓝 p)) (hv : Tendsto v l (𝓝 ω))
    (h : ∀ i, Minimizes (z i).1 (z i).2.1 (z i).2.2 (v i)) :
    Minimizes p.1 p.2.1 p.2.2 ω := by
  refine ⟨limit_ti hv (Eventually.of_forall fun i => (h i).1),?_⟩
  intro η hη
  exact le_of_tendsto_of_tendsto
    (energy_continuous.continuousAt.tendsto.comp (hz.prodMk_nhds hv))
    (energy_continuous.continuousAt.tendsto.comp (hz.prodMk_nhds (tendsto_const_nhds (x := η))))
    (Eventually.of_forall fun i => (h i).2 _ hη)

theorem pressure_continuous :
    Continuous (fun z : Parameters => pressure z.1 z.2.1 z.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_of_subseq_tendsto
  intro z hz
  choose v hv using fun n => ti_exists (z n).1 (z n).2.1 (z n).2.2
  obtain ⟨ω,u,_,hu,he⟩ := ti_subseq (m := v) (fun i => (hv i).1)
  have h := min_limit (hz.comp hu.tendsto_atTop) he (fun n => hv _)
  have hs := (energy_continuous.continuousAt.tendsto.comp
    ((hz.comp hu.tendsto_atTop).prodMk_nhds he)).neg
  refine ⟨u,?_⟩
  simpa only [Function.comp_def, fun n => (hv n).pressure,h.pressure,neg_neg] using hs

theorem M_upper : UpperSemicontinuous magnetization := by
  intro p r hr
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨z,hz,hb⟩ := exists_seq_forall_of_frequently hn
  choose v hv he _ using fun n => M_attained (z n).1 (z n).2.1 (z n).2.2
  obtain ⟨ω,u,_,hu,hw⟩ := ti_subseq (m := v) (fun i => (hv i).1.1)
  have h := min_limit (hz.comp hu.tendsto_atTop) hw (fun n => (hv _).1)
  have hl : r ≤ transverse ω := by
    apply ge_of_tendsto (continuous_transverse.continuousAt.tendsto.comp hw)
    refine Eventually.of_forall fun n => ?_
    change r ≤ transverse (v (u n))
    rw [he]
    exact le_of_not_gt (hb (u n))
  exact (not_le.mpr hr) (hl.trans h.le_M)

theorem M_zero_continuous (p : Parameters) (hp : magnetization p = 0) :
    ContinuousAt magnetization p := by
  apply continuousAt_iff_lower_upperSemicontinuousAt.mpr
  refine ⟨?_,M_upper p⟩
  intro b hb
  rw [hp] at hb
  exact Eventually.of_forall fun q => hb.trans_le (M_nonneg q.1 q.2.1 q.2.2)

theorem open_plane : IsOpen easyPlane :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_snd.fst.abs (continuous_const.mul continuous_fst))

variable {t K μ ν : ℝ} {ω η : State}

theorem orbit_energy (ω : State) (t K μ : ℝ) :
    Differentiable ℝ (fun s => densityEnergy t K μ (orbit ω s)) := by
  have hv (w) := orbit_differentiable ω w
  unfold densityEnergy rho corr pairs joint
  fun_prop

theorem Minimizes.stationary_orbit (h : Minimizes t K μ ω) :
    HasDerivAt (fun s => densityEnergy t K μ (orbit ω s)) 0 0 := by
  have he : IsLocalMin (fun s => densityEnergy t K μ (orbit ω s)) 0 := by
    refine Eventually.of_forall fun s => ?_
    simp only [orbit_zero]
    exact h.2 _ (h.1.spin (circle_param s))
  have hd := (orbit_energy ω t K μ 0).hasDerivAt
  rw [he.deriv_eq_zero] at hd
  exact hd

theorem shared_zero (h : Minimizes t K μ ω) (k : Minimizes t K ν ω) (hne : μ ≠ ν) :
    (amplitude ω).re = 0 := by
  have hd := h.stationary_orbit.add ((orbit_rho h.1.1).const_mul (μ-ν))
  have hk := k.stationary_orbit
  simp only [fun s => energy_at t K μ ν (orbit ω s)] at hk
  have he := hd.unique hk
  rw [zero_add] at he
  linarith [ (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne) ]

theorem no_plateau (hm : 0 < M t K μ) (k : Minimizes t K ν η)
    (hne : μ ≠ ν) (hr : FixedDensity t K μ (rho ω)) : rho ω ≠ rho η := by
  intro he
  obtain ⟨ξ,hξ,hx,_⟩ := M_attained t K μ
  have hb := hξ.1.also k ((hr _ hξ.1).trans he)
  rw [transverse_eq hξ.1.1.1,shared_zero hξ.1 hb hne,mul_zero] at hx
  exact hm.ne hx

theorem plateau_disordered {r : ℝ}
    (hp : pressure t K ν = pressure t K μ + (ν-μ)*r)
    {x : ℝ} (hx : μ < x) (hy : x < ν)
    (hq : pressure t K x = pressure t K μ + (x-μ)*r) :
    FixedDensity t K x r ∧ M t K x = 0 := by
  have ht (ω : State) (h : Minimizes t K x ω) : rho ω = r := by
    have h₁ := h.support μ
    have h₂ := h.support ν
    exact le_antisymm (le_of_mul_le_mul_left (by linarith) (sub_pos.mpr hy))
      (le_of_mul_le_mul_left (by linarith) (sub_pos.mpr hx))
  refine ⟨ht,?_⟩
  obtain ⟨ω,h,he,_⟩ := M_attained t K x
  have hh : Minimizes t K μ ω := by
    apply min_iff.mpr
    refine ⟨h.1.1,?_⟩
    rw [energy_at t K x μ,h.1.pressure,ht ω h.1,hq]
    ring
  rw [← he,transverse_eq h.1.1.1,shared_zero h.1 hh hx.ne',mul_zero]

end XY.Square
