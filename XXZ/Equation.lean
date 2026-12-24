module

public import XXZ.Thermal
public import XY.Pressure

/-!
# Particle–hole symmetry and the pressure derivative
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

variable {t K μ ν : ℝ} {ω η : State}

theorem joint_holes {X : Type} [Fintype X] {m : Word X → ℂ} (hm : m ∈ ensembles X) (x y : X) :
    joint (holes m) x y = 1 - pair m x x - pair m y y + joint m x y := by
  refine ensemble_induction hm (fun n =>
    joint (holes n) x y = 1 - pair n x x - pair n y y + joint n x y)
    (isClosed_eq (by unfold joint holes; fun_prop) (by unfold joint pair; fun_prop)) ?_ ?_
  · intro u hu v hv a b _ _ hab
    simp only [joint, pair, holes, Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.smul_re,
      smul_eq_mul] at *
    linarith only [congrArg (a * ·) hu,congrArg (b * ·) hv,hab]
  · intro ψ hψ
    have hxy : wordOp (flipW [(x,true),(x,false),(y,true),(y,false)]) =
        (1 - hop x x) * (1 - hop y y) := by
      rw [← eq_sub_of_add_eq (anti_commute x), ← eq_sub_of_add_eq (anti_commute y)]
      simp [flipW, Matrix.mul_assoc]
    rw [joint, holes, pureMoments, hxy, sub_mul, one_mul, mul_sub, mul_one,
      ev_sub, ev_sub, ev_sub, ev_one, hψ, pair_pure, pair_pure, joint_pure]
    simp only [Complex.sub_re, Complex.ofReal_one, Complex.one_re]
    ring

theorem TI_joint_holes (h : TI ω) (x y : Cell) :
    joint (holes ω) x y = 1 - 2 * rho ω + joint ω x y := by
  let F : Finset Cell := {x,y}
  let f : F ↪ Cell := Function.Embedding.subtype _
  have he := joint_holes (h.1 _ f) (⟨x,by simp [F]⟩) (⟨y,by simp [F]⟩)
  change joint (holes ω) x y = 1 - pair ω x x - pair ω y y + joint ω x y at he
  rw [he, diag_pair h, diag_pair h]
  ring

theorem pairs_holes (h : TI ω) : pairs (holes ω) = 2 - 4 * rho ω + pairs ω := by
  simp only [pairs, TI_joint_holes h,Fintype.sum_bool]
  ring

theorem energy_holes (t K μ : ℝ) (h : TI ω) :
    densityEnergy t K (4*K - μ) (holes ω) = densityEnergy t K μ ω + μ - 2*K := by
  have he (a) : (corr (holes ω) 0 (step a)).re = (corr ω 0 (step a)).re :=
    local_holes_pair h.1 (step_ne a)
  simp only [densityEnergy, he, rho_holes h.1, pairs_holes h]
  ring

theorem Minimizes.holes (h : Minimizes t K μ ω) : Minimizes t K (4*K-μ) (XY.holes ω) := by
  refine ⟨h.1.holes,?_⟩
  intro η he
  rw [energy_holes t K μ h.1]
  have hv := h.2 _ he.holes
  have hi := energy_holes t K (4*K-μ) he
  rw [sub_sub_cancel] at hi
  linarith

theorem pressure_holes (t K μ : ℝ) :
    pressure t K (4*K - μ) = pressure t K μ - μ + 2*K := by
  obtain ⟨ω,h⟩ := ti_exists t K μ
  have he := h.holes.pressure
  rw [energy_holes _ _ _ h.1,h.pressure] at he
  linarith

theorem Minimizes.support (h : Minimizes t K μ ω) (ν : ℝ) :
    XY.Square.pressure t K μ + (ν-μ)*rho ω ≤ XY.Square.pressure t K ν := by
  obtain ⟨η,hη⟩ := ti_exists t K ν
  have hv := hη.2 _ h.1
  rw [hη.pressure] at hv
  have he := h.pressure
  unfold densityEnergy at hv he
  linarith

theorem Minimizes.monotone (h : Minimizes t K μ ω) (k : Minimizes t K ν η) (hle : μ < ν) :
    rho ω ≤ rho η := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hle)
  linarith [h.support ν,k.support μ]

theorem Minimizes.also (h : Minimizes t K μ ω) (k : Minimizes t K ν η)
    (he : rho ω = rho η) : Minimizes t K ν ω := by
  refine ⟨h.1,fun ξ hx => le_trans ?_ (k.2 ξ hx)⟩
  have hv := h.2 _ k.1
  rw [densityEnergy, densityEnergy, he] at hv ⊢
  linarith

theorem energy_at (t K μ ν : ℝ) (ω : State) :
    densityEnergy t K ν ω = densityEnergy t K μ ω + (μ-ν)*rho ω := by
  unfold densityEnergy
  ring

theorem minimizes_limit {ι : Type} {l : Filter ι} [l.NeBot] {m : ι → State} {v : ι → ℝ}
    (hv : Tendsto v l (𝓝 μ)) (hm : Tendsto m l (𝓝 ω))
    (h : ∀ i, Minimizes t K (v i) (m i)) : Minimizes t K μ ω := by
  have hc := (continuous_rho.continuousAt.tendsto.comp hm)
  refine ⟨limit_ti hm (Eventually.of_forall fun i => (h i).1),?_⟩
  intro η hη
  have hu := ((continuous_densityEnergy t K μ).continuousAt.tendsto.comp hm).add
    (((tendsto_const_nhds (x := μ)).sub hv).mul hc)
  have hw : Tendsto (fun i => densityEnergy t K μ η + (μ-v i)*rho η) l
      (𝓝 (densityEnergy t K μ η + (μ-μ)*rho η)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.sub hv).mul tendsto_const_nhds)
  have hb := le_of_tendsto_of_tendsto hu hw (Eventually.of_forall fun i => by
    simp only [Function.comp_apply, ← energy_at]
    exact (h i).2 _ hη)
  simpa using hb

def chosen (t K μ : ℝ) : State := (ti_exists t K μ).choose
def selected (t K μ : ℝ) := rho (chosen t K μ)

theorem chosen_min (t K μ : ℝ) : Minimizes t K μ (chosen t K μ) := (ti_exists t K μ).choose_spec

def FixedDensity (t K μ r : ℝ) : Prop := ∀ ω, Minimizes t K μ ω → rho ω = r

theorem Agree.fixed (ha : Agree t K μ) (h : Minimizes t K μ ω) : FixedDensity t K μ (rho ω) :=
  fun η hη => congrArg Complex.re (ha η ω hη h [(0,true),(0,false)] (by decide))

theorem density_limit {r : ℝ} (hd : FixedDensity t K μ r) {ι : Type} {l : Filter ι}
    [l.IsCountablyGenerated] {m : ι → State} {v : ι → ℝ} (hv : Tendsto v l (𝓝 μ))
    (h : ∀ i, Minimizes t K (v i) (m i)) : Tendsto (fun i => rho (m i)) l (𝓝 r) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨η,w,_,hw,hη⟩ := ti_subseq (m := m ∘ u) (fun i => (h _).1)
  have hv' := (hv.comp hu).comp hw.tendsto_atTop
  have hk := minimizes_limit hv' hη (fun n => h _)
  rw [← hd η hk]
  exact ⟨w,continuous_rho.continuousAt.tendsto.comp hη⟩

theorem FixedDensity.selected_limit {r : ℝ} (hd : FixedDensity t K μ r) :
    Tendsto (selected t K) (𝓝 μ) (𝓝 r) :=
  density_limit hd tendsto_id (chosen_min t K)

theorem FixedDensity.deriv {r : ℝ} (hd : FixedDensity t K μ r) :
    HasDerivAt (pressure t K) r μ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hv := hd.selected_limit.mono_left (nhdsWithin_le_nhds (s := {μ}ᶜ))
  have hm : Tendsto (fun ν => min r (selected t K ν)) (𝓝[≠] μ) (𝓝 r) := by
    simpa only [min_self] using (tendsto_const_nhds (x := r)).min hv
  have hM : Tendsto (fun ν => max r (selected t K ν)) (𝓝[≠] μ) (𝓝 r) := by
    simpa only [max_self] using (tendsto_const_nhds (x := r)).max hv
  have hsl : ∀ᶠ ν in 𝓝[≠] μ, slope (pressure t K) μ ν ∈ Set.Icc (min r (selected t K ν))
      (max r (selected t K ν)) := by
    filter_upwards [self_mem_nhdsWithin] with ν hν
    have hne : ν ≠ μ := hν
    have hp := (chosen_min t K μ).support ν
    have hq := (chosen_min t K ν).support μ
    rw [hd _ (chosen_min t K μ)] at hp
    change pressure t K ν + (μ-ν)*selected t K ν ≤ _ at hq
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hb := sub_neg.mpr hlt
      exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg hb).mpr (by linarith)),
        ((div_le_iff_of_neg hb).mpr (by linarith)).trans (le_max_left _ _)⟩
    · have hb := sub_pos.mpr hgt
      exact ⟨(min_le_left _ _).trans ((le_div_iff₀ hb).mpr (by linarith)),
        ((div_le_iff₀ hb).mpr (by linarith)).trans (le_max_right _ _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hM
    (hsl.mono fun _ h => h.1) (hsl.mono fun _ h => h.2)

end XY.Square
