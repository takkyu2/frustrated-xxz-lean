module

public import XXZ.Hard

/-!
# Exact pressure plateau and necessary lower-edge condition for strong repulsion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

variable {t K h μ a : ℝ} {ω : State}

theorem variational_bound (t K μ : ℝ) (h : TI ω) :
    -densityEnergy t K μ ω ≤ pressure t K μ := by
  obtain ⟨η,hη⟩ := ti_exists t K μ
  have he := hη.2 ω h
  rw [hη.pressure] at he
  exact neg_le.mp he

def Margin (t K a : ℝ) : Prop :=
  ∀ ω, TI ω → a * |rho ω - 1/2| ≤ densityEnergy t K (2*K) ω + pressure t K (2*K)

theorem margin_of_equal (he : pressure t K (2*K+h) = pressure t K (2*K) + h/2) :
    Margin t K |h| := by
  intro ω hw
  have hp := variational_bound t K (2*K+h) hw
  have hn := variational_bound t K (4*K-(2*K+h)) hw
  rw [pressure_holes,he] at hn
  rw [he] at hp
  rw [← abs_mul,abs_le]
  unfold densityEnergy at hp hn ⊢
  constructor <;> linarith

theorem Margin.equal (hm : Margin t K a) (hh : |h| ≤ a) :
    pressure t K (2*K+h) = pressure t K (2*K) + h/2 := by
  refine le_antisymm ?_ (center_lower _ _ _)
  obtain ⟨ω,hw⟩ := ti_exists t K (2*K+h)
  have he := hw.pressure
  have hv := hm ω hw.1
  have hl : h*(rho ω-1/2) ≤ a*|rho ω-1/2| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hh (abs_nonneg _)))
  unfold densityEnergy at hv he
  linarith

theorem margin_of_plateau (ha : a ∈ plateau t K) : Margin t K a := by
  have hm := margin_of_equal (ha.2 a (abs_of_nonneg ha.1).le)
  rwa [abs_of_nonneg ha.1] at hm

theorem width_margin (t K : ℝ) : Margin t K (width t K) := by
  intro ω h
  rcases (abs_nonneg (rho ω-1/2)).eq_or_lt with he|hp
  · rw [← he,mul_zero]
    linarith only [variational_bound t K (2*K) h]
  rw [← le_div_iff₀ hp]
  exact csSup_le (s := plateau t K) ⟨_,zero_plateau t K⟩ fun _ ha =>
    (le_div_iff₀ hp).mpr (margin_of_plateau ha ω h)

theorem plateau_exact (t K h : ℝ) :
    pressure t K (2*K+h) = pressure t K (2*K) + h/2 ↔ |h| ≤ width t K := by
  refine ⟨fun he => ?_,(width_margin _ _).equal⟩
  exact le_csSup (s := plateau t K) ⟨_,plateau_bound t K⟩
    ⟨abs_nonneg _,fun _ hh => (margin_of_equal he).equal hh⟩

theorem edge_value (t K : ℝ) :
    pressure t K (lowerEdge t K) = pressure t K (2*K) - K + lowerEdge t K / 2 := by
  have hh := (plateau_exact t K (-width t K)).mpr
    (by rw [abs_neg,abs_of_nonneg (width_bounds t K).1])
  rw [← sub_eq_add_neg] at hh
  rw [lowerEdge,hh]
  ring

theorem incompressible (hh : |h| < width t K) :
    HasDerivAt (filling t K) 0 (2*K+h) := by
  have hr : ∀ᶠ μ in 𝓝 (2*K+h), |μ - 2*K| < width t K :=
    (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
      (by change |2*K+h-2*K| < _; simpa using hh)
  apply (hasDerivAt_const (2*K+h) (1/2 : ℝ)).congr_of_eventuallyEq
  filter_upwards [hr] with μ hμ
  have he := (plateau_density hμ).2.2.deriv
  rw [add_sub_cancel] at he
  exact he

theorem edge_test (t : ℝ) (K : ℝ) (hw : HardSquare ω) :
    t * kinetic ω ≤ lowerEdge t K * defect ω + (pressure t K (2*K) - K) := by
  have he := (hw.trial t (lowerEdge t K)).trans (uncompressed_floor t K _)
  rw [edge_value] at he
  unfold defect
  linarith

theorem pressure_units (ht : 0 < t) (K μ : ℝ) :
    pressure t K μ = t * pressure 1 (K / t) (μ / t) := by
  have he (ω : State) :
      densityEnergy t K μ ω = t * densityEnergy 1 (K/t) (μ/t) ω := by
    unfold densityEnergy
    field_simp
  obtain ⟨ω,h⟩ := ti_exists t K μ
  have hw : Minimizes 1 (K/t) (μ/t) ω := by
    refine ⟨h.1,?_⟩
    intro η hη
    apply le_of_mul_le_mul_left _ ht
    rw [← he,← he]
    exact h.2 _ hη
  have hp := he ω
  rw [h.pressure,hw.pressure,mul_neg] at hp
  exact neg_injective hp

theorem pressure_center_units (ht : 0 < t) (K : ℝ) :
    pressure t K (2*K) - K = t * (pressure 1 (K/t) (2*(K/t)) - K/t) := by
  rw [pressure_units ht, mul_div_assoc, mul_sub, mul_div_cancel₀ _ ht.ne']

theorem edge_lower (r : ℝ) (hr : r < Csquare) :
    ∃ N : ℝ, ∀ t K, 0 < t → N ≤ K/t → r < lowerEdge t K / t := by
  obtain ⟨q,⟨ω,h,hp,rfl⟩,hq⟩ := exists_lt_of_lt_csSup (s := ratios) ⟨_,ratios_zero⟩ hr
  rw [lt_div_iff₀ hp] at hq
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((center_limit (t := 1) one_pos).eventually
    (gt_mem_nhds (sub_pos.mpr hq)))
  refine ⟨N,fun t K ht hK => ?_⟩
  have hh := edge_test t K h
  rw [pressure_center_units ht] at hh
  have he := mul_lt_mul_of_pos_left (hN _ hK) ht
  rw [lt_div_iff₀ ht]
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [he,hh]

end XY.Square
