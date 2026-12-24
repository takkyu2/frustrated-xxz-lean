module

public import XXZ.FiniteLee
public import XXZ.Condensation
public import XXZ.Edge

/-!
# Directional support of a compact face of translation-invariant states
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric

variable {t K μ x : ℝ} {ω : State} {U : Set State} {V : State → ℝ}

def value (U : Set State) (V : State → ℝ) (x : ℝ) :=
  sSup ((fun ω => x * transverse ω + V ω) '' U)

theorem value_attain (hu : IsCompact U) (hne : U.Nonempty) (hv : Continuous V) (x : ℝ) :
    ∃ ω ∈ U, value U V x = x * transverse ω + V ω ∧
      ∀ η ∈ U, x * transverse η + V η ≤ value U V x := by
  have hc : Continuous (fun ω => x * transverse ω + V ω) :=
    (continuous_const.mul continuous_transverse).add hv
  obtain ⟨w,hw,hm⟩ := hu.exists_isMaxOn hne hc.continuousOn
  have he : value U V x = x*transverse w + V w := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨w,hw,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  exact ⟨w,hw,he,fun _ hy => (hm hy).trans_eq he.symm⟩

def tilt (t K μ : ℝ) := value {ω | TI ω} (fun ω => -densityEnergy t K μ ω)

def cone (t K μ : ℝ) (V : State → ℝ) := value {ω | Minimizes t K μ ω} V

theorem tilt_max (t K μ x : ℝ) :
    ∃ ω, TI ω ∧ tilt t K μ x = x*transverse ω - densityEnergy t K μ ω ∧
      ∀ η, TI η → x*transverse η - densityEnergy t K μ η ≤ tilt t K μ x := by
  obtain ⟨w,h⟩ := ti_exists t K μ
  exact value_attain ti_compact ⟨w,h.1⟩ (continuous_densityEnergy t K μ).neg x

theorem cone_max (t K μ : ℝ) (hv : Continuous V) (x : ℝ) :
    ∃ ω, Minimizes t K μ ω ∧ cone t K μ V x = x*transverse ω + V ω ∧
      ∀ η, Minimizes t K μ η → x*transverse η + V η ≤ cone t K μ V x :=
  value_attain (min_compact t K μ) (ti_exists t K μ) hv x

theorem cone_le (hv : Continuous V) (h : Minimizes t K μ ω) (x : ℝ) :
    x * transverse ω + V ω ≤ cone t K μ V x := (cone_max t K μ hv x).choose_spec.2.2 _ h

theorem cone_mono (t K μ : ℝ) (hv : Continuous V)
    (hs : ∀ ω, Minimizes t K μ ω → V (phase (-1) ω) = V ω) :
    MonotoneOn (cone t K μ V) (Set.Ioi 0) := by
  intro x hx y _ hxy
  obtain ⟨ω,h,he,_⟩ := cone_max t K μ hv x
  have hz : ‖(-1:ℂ)‖ = 1 := by simp
  have hp := h.phase hz
  have ht : transverse (phase (-1) ω) = -transverse ω := by
    rw [transverse_eq hp.1.1,transverse_eq h.1.1,phase_amplitude]
    simp
  have hb := cone_le hv hp x
  rw [ht,hs ω h,he] at hb
  have hn : 0 ≤ transverse ω := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ x * transverse ω)
    (show 0 < x from hx)
  exact he.le.trans ((add_le_add_left (mul_le_mul_of_nonneg_right hxy hn) _).trans (cone_le hv h y))

end XY.Square.Ray
