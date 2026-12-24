module

public import J1J2.ZeroX

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

variable {ω : State} {t K g : ℝ} {ι : Type} {l : Filter ι}
  {u r s : ι → ℝ} {v : ι → State}

theorem phase_ti (h : TI ω) {z : ℂ} (hz : ‖z‖ = 1) : TI (XY.phase z ω) :=
  h.stationary.rotate (q := fun _ => z) (fun _ => hz) (by intros; rfl)

theorem Ground.phase (h : Ground t K g ω) {z : ℂ} (hz : ‖z‖ = 1) :
    Ground t K g (XY.phase z ω) := by
  refine ⟨phase_ti h.1 hz,fun ξ he => ?_⟩
  rw [← density_twist,twist_phase,density_phase hz,density_twist]
  exact h.2 _ he

theorem continuous_phase (z : ℂ) : Continuous (XY.phase z) := by
  apply continuous_pi
  intro w
  simp only [phase,rotate]
  fun_prop

theorem transverse_continuity (hv : Tendsto v l (𝓝 ω)) (hω : TI ω)
    (ht : Tendsto u l (𝓝 t)) (hk : Tendsto r l (𝓝 K)) (hg : Tendsto s l (𝓝 g))
    (hu : g < 1/2) (hp : 0 < t)
    (h : ∀ᶠ i in l, 0 ≤ u i ∧ 0 ≤ r i ∧ 0 ≤ s i ∧ Ground (u i) (r i) (s i) (v i)) :
    Tendsto (fun i => bX (v i)) l (𝓝 (bX ω)) := by
  have he := atom_continuity false (twist_continuous.continuousAt.tendsto.comp hv)
    (twist_ti hω) ht hk hg hu (show 0 < 2*t by positivity)
    (h.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.twist_min⟩)
  have hs (v) : atom false (twist v) = bX v := x_twist v
  simp only [Function.comp_apply,hs] at he
  exact he

theorem plane_continuity (hv : Tendsto v l (𝓝 ω)) (hω : TI ω)
    (ht : Tendsto u l (𝓝 t)) (hk : Tendsto r l (𝓝 K)) (hg : Tendsto s l (𝓝 g))
    (hu : g < 1/2) (hp : 0 < t)
    (h : ∀ᶠ i in l, 0 ≤ u i ∧ 0 ≤ r i ∧ 0 ≤ s i ∧ Ground (u i) (r i) (s i) (v i)) :
    Tendsto (fun i => bX (v i) + bY (v i)) l (𝓝 (bX ω + bY ω)) := by
  apply (transverse_continuity hv hω ht hk hg hu hp h).add
  exact transverse_continuity ((continuous_phase _).continuousAt.tendsto.comp hv)
    (phase_ti hω Complex.norm_I) ht hk hg hu hp
    (h.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.phase Complex.norm_I⟩)

theorem longitudinal_continuity (hv : Tendsto v l (𝓝 ω)) (hω : TI ω)
    (ht : Tendsto u l (𝓝 t)) (hk : Tendsto r l (𝓝 K)) (hg : Tendsto s l (𝓝 g))
    (hu : g < 1/2) (hp : 0 < K)
    (h : ∀ᶠ i in l, 0 ≤ u i ∧ 0 ≤ r i ∧ 0 ≤ s i ∧ Ground (u i) (r i) (s i) (v i)) :
    Tendsto (fun i => bZ (v i)) l (𝓝 (bZ ω)) := by
  have he := atom_continuity true (twist_continuous.continuousAt.tendsto.comp hv)
    (twist_ti hω) ht hk hg hu hp
    (h.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.twist_min⟩)
  simp only [Function.comp_apply,z_twist] at he
  exact he

theorem z_floor (ht : 0 ≤ t) (hk : 0 < K) (hg : 0 ≤ g) (hu : g < 1/2)
    (h : Ground t K g ω) :
    1/4 - 3*Real.sqrt ((1+g)*4*t/((1-2*g)*K)) / 2 ≤ bZ ω := by
  have he := Instrument.Bound.root (infrared true ht hk.le hg hu.le h.twist_min
    (weighted_pos (q:=true) hu hk)) (kernel_pos _ h.twist_min.1)
  have hs : kernel true (twist ω) 0 = 1/4 := by
    rw [kernel_z]
    simp [zcorr,checker,checker_formula h.1,joint_diag h.1]
  have hd : irFactor true t K g = (1+g)*4*t/((1-2*g)*K) := by
    simp only [irFactor,Instrument.weight,strength,ite_true]
    have : 0 < 1-2*g := by linarith
    field_simp
    ring
  change kernel true (twist ω) 0 - 3*Real.sqrt (irFactor true t K g)/2 ≤ atom true (twist ω) at he
  rwa [z_twist,hs,hd] at he

theorem strong_axis (ht : 0 ≤ t) (hk : 0 < K) (hg : 0 ≤ g) (hu : g < 1/2)
    (h : Ground t K g ω) (hlarge : (1+g)*256*t ≤ (1-2*g)*K) :
    1/16 ≤ bZ ω := by
  apply le_trans _ (z_floor ht hk hg hu h)
  have hd : 0 < 1-2*g := by linarith
  have hl : Real.sqrt ((1+g)*4*t/((1-2*g)*K)) ≤ 1/8 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num,?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith only [hlarge]
  linarith only [hl]

theorem physical_thermodynamic (g η : ℝ) :
    Tendsto (boxMin (1/2) η g) atTop (𝓝 (energyDensity g η)) := by
  rw [energy_eq]
  exact thermodynamic _ _ _

end FrustratedXXZ
