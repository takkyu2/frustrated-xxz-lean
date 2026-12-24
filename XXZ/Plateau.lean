module

public import XXZ.Number
public import XXZ.PlateauModel

/-!
# Exact finite-volume equivalence and the plateau criterion in the bulk
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

variable {t K μ a h : ℝ} {L : ℕ} {m : ℤ} {ψ : Wave (Site L)}

theorem box_center_lower (t K h : ℝ) (L : ℕ) :
    boxPressure t K (2*K) L + h/2 ≤ boxPressure t K (2*K+h) L := by
  obtain ⟨ψ,m,hg,hn,hf,hc⟩ := centered_pair t K L
  have ha := number_support hg hn (2*K+h)
  have hb := number_support hf hc (2*K+h)
  rw [add_sub_cancel_left,Int.cast_sub,Int.cast_natCast] at hb
  rw [add_sub_cancel_left] at ha
  have hv := volume_pos L
  change _ + h * (volume L - (m:ℝ)) / volume L ≤ _ at hb
  field_simp at ha hb ⊢
  apply le_of_mul_le_mul_left _ hv
  linarith

theorem center_lower (t K h : ℝ) :
    pressure t K (2*K) + h/2 ≤ pressure t K (2*K+h) :=
  le_of_tendsto_of_tendsto ((box_pressure_limit t K (2*K)).add_const (h/2))
    (box_pressure_limit t K (2*K+h)) (Eventually.of_forall (box_center_lower t K h))

theorem box_min_energy (t K μ : ℝ) (hu : mass ψ = 1) :
    -boxPressure t K μ L * volume L ≤ energy t K μ L ψ := by
  obtain ⟨φ,hg⟩ := exists_ground t K μ L
  rw [hg.pressure, neg_div, neg_neg, div_mul_cancel₀ _ (volume_pos _).ne']
  exact hg.2 _ hu

theorem gap_to_pressure (hg : ChargeGap t K L a) (hh : |h| ≤ a) :
    boxPressure t K (2*K+h) L = boxPressure t K (2*K) L + h/2 := by
  refine le_antisymm ?_ (box_center_lower _ _ _ _)
  obtain ⟨ψ,n,hψ,hn⟩ := sector_ground t K (2*K+h) L
  have he := hg n ψ hn hψ.1
  have hb : h * ((n:ℝ) - volume L/2) ≤ a * |(n:ℝ) - volume L/2| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hh (abs_nonneg _)))
  rw [hψ.pressure, div_le_iff₀ (volume_pos L), energy_chemical t K (2*K) _ hn hψ.1]
  linarith

theorem gap_iff (t K : ℝ) (L : ℕ) (ha : 0 ≤ a) :
    ChargeGap t K L a ↔ ∀ h : ℝ, |h| ≤ a →
      boxPressure t K (2*K+h) L = boxPressure t K (2*K) L + h/2 := by
  refine ⟨fun hg _ => gap_to_pressure hg,?_⟩
  intro hp n ψ hn hu
  have hb (h) (hh : |h| ≤ a) :
      -boxPressure t K (2*K) L * volume L + h*((n:ℝ) - volume L/2) ≤ energy t K (2*K) L ψ := by
    have he := box_min_energy t K (2*K+h) hu
    rw [hp h hh,energy_chemical t K (2*K) _ (show HasCount n ψ from hn) hu] at he
    linarith
  rcases le_total 0 ((n:ℝ) - volume L/2) with h|h
  · rw [abs_of_nonneg h]
    exact hb a (abs_of_nonneg ha).le
  · rw [abs_of_nonpos h]
    simpa only [neg_mul,mul_neg] using hb (-a) (by rw [abs_neg,abs_of_nonneg ha])

theorem odd_no_gap (t K : ℝ) (hL : Odd (L+3)) (ha : 0 < a) : ¬ChargeGap t K L a := by
  intro hg
  have he := gap_to_pressure hg (abs_of_pos ha).le
  have ho := odd_pressure t K a hL
  rw [he,abs_of_pos ha] at ho
  exact (not_le_of_gt (div_pos ha (mul_pos two_pos (volume_pos L)))) (by linarith)

def plateau (t K : ℝ) := {a : ℝ | 0 ≤ a ∧ ∀ h : ℝ, |h| ≤ a →
    pressure t K (2*K+h) = pressure t K (2*K) + h/2}

theorem zero_plateau (t K : ℝ) : 0 ∈ plateau t K := by
  refine ⟨le_rfl,fun h hh => ?_⟩
  simp [abs_nonpos_iff.mp hh]

theorem plateau_bound (t K : ℝ) : ∀ a ∈ plateau t K, a ≤ 2 * pressure t K (2*K) := by
  rintro a ⟨ha,hp⟩
  have hb := (le_max_right _ _).trans (pressure_floor t K (2*K+a))
  rw [hp a (abs_of_nonneg ha).le] at hb
  linarith

theorem width_bounds (t K : ℝ) : 0 ≤ width t K ∧ width t K ≤ 2 * pressure t K (2*K) :=
  ⟨le_csSup ⟨_,plateau_bound t K⟩ (zero_plateau t K),
    csSup_le ⟨_,zero_plateau t K⟩ (plateau_bound t K)⟩

theorem inside_width (ha : |h| < width t K) :
    pressure t K (2*K+h) = pressure t K (2*K) + h/2 := by
  obtain ⟨a,hm,he⟩ := exists_lt_of_lt_csSup (s := plateau t K) ⟨0,zero_plateau t K⟩ ha
  exact hm.2 _ he.le

theorem plateau_density (ha : |h| < width t K) :
    FixedDensity t K (2*K+h) (1/2) ∧ M t K (2*K+h) = 0 ∧
      HasDerivAt (pressure t K) (1/2) (2*K+h) := by
  obtain ⟨a,hm,he⟩ := exists_lt_of_lt_csSup (s := plateau t K) ⟨0,zero_plateau t K⟩ ha
  have h1 := hm.2 (-a) (by rw [abs_neg, abs_of_nonneg hm.1])
  have h2 := hm.2 a (abs_of_nonneg hm.1).le
  have h3 := hm.2 h he.le
  have hi := plateau_disordered (t := t) (K := K) (μ := 2*K + -a) (ν := 2*K + a)
    (r := 1/2) (x := 2*K+h) (by linarith) (by linarith [(abs_lt.mp he).1])
    (by linarith [(abs_lt.mp he).2]) (by linarith)
  exact ⟨hi.1,hi.2,hi.1.deriv⟩

theorem width_of_gaps (ha : 0 ≤ a) (hg : ∃ᶠ L in atTop, ChargeGap t K L a) :
    a ≤ width t K := by
  apply le_csSup (s := plateau t K) ⟨_,plateau_bound t K⟩
  refine ⟨ha,fun h hh => ?_⟩
  obtain ⟨u,hu,hf⟩ := exists_seq_forall_of_frequently hg
  exact tendsto_nhds_unique_of_eventuallyEq ((box_pressure_limit t K (2*K+h)).comp hu)
    (((box_pressure_limit t K (2*K)).add_const (h/2)).comp hu)
      (Eventually.of_forall (fun n => gap_to_pressure (hf n) hh))

end XY.Square
