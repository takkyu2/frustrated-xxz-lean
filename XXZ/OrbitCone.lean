module

public import XXZ.ReversePath
public import XXZ.WindowRay

/-!
# Aligned extreme points for a neutral window penalty
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r M R ε : ℝ}

variable {d : Bool}

variable {C : Spot}


variable {V U : State → ℝ}

theorem ordinate_eq (h : Local ω) : ordinate ω = -2 * (amplitude ω).im := by
  rw [ordinate,creation_amplitude h,← show amplitude ω = ω [(0,false)] from rfl]
  simp
  ring

theorem transverse_i (h : Minimizes t K μ ω) :
    transverse (phase Complex.I ω) = ordinate ω := by
  rw [transverse_eq (h.phase Complex.norm_I).1.1,ordinate_eq h.1.1,phase_amplitude]
  simp

theorem align_y (h : Minimizes t K μ ω) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ transverse (phase z ω) = 0 ∧ transverse ω ≤ ordinate (phase z ω) := by
  have he : ∃ z : ℂ, ‖z‖ = 1 ∧ z * amplitude ω = -Complex.I * (‖amplitude ω‖ : ℂ) := by
    by_cases hn : amplitude ω = 0
    · exact ⟨1,norm_one,by simp [hn]⟩
    exact ⟨-Complex.I * (‖amplitude ω‖ : ℂ) / amplitude ω,by
      rw [norm_div,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _),one_mul,div_self (norm_ne_zero_iff.mpr hn)],
      div_mul_cancel₀ _ hn⟩
  obtain ⟨z,hz,he⟩ := he
  refine ⟨z,hz,?_⟩
  rw [transverse_eq (h.phase hz).1.1,ordinate_eq (h.phase hz).1.1,phase_amplitude,he,
    transverse_eq h.1.1]
  simp
  linarith [Complex.re_le_norm (amplitude ω)]

theorem window_rotate {z : ℂ} (hz : ‖z‖ = 1) (ω : State) (F : Finset Cell) :
    window (phase z ω) F = window ω F := by
  have hh (x y) : corr (phase z ω) x y = corr ω x y := phase_neutral hz _ _ (by simp [charge])
  simp only [window,hh]

theorem window_ordinate (h : Minimizes t K μ ω) (F : Finset Cell) (x : ℝ) :
    x * ordinate ω - window ω F ≤ Ray.cone t K μ (fun η => -window η F) x := by
  have hu := Ray.cone_le (V := fun η => -window η F) (continuous_window F).neg (h.phase Complex.norm_I) x
  simpa only [transverse_i h,window_rotate Complex.norm_I,sub_eq_add_neg] using hu

theorem aligned_peak (t K μ : ℝ) (F : Finset Cell) {x : ℝ} (hx : 0 < x) :
    ∃ ω, Extremal t K μ ω ∧ transverse ω = 0 ∧
      Ray.cone t K μ (fun η => -window η F) x = x * ordinate ω - window ω F := by
  obtain ⟨v,hv,he,_⟩ := Ray.cone_max (V := fun η => -window η F) t K μ (continuous_window F).neg x
  have hc : Continuous (fun ω => x * transverse ω - window ω F) :=
    (continuous_const.mul continuous_transverse).sub (continuous_window F)
  obtain ⟨w,hw,hl,hk⟩ := peak (min_compact t K μ) hv hc (by
    intro a b c hm
    rw [transverse_mid a b c hm,window_mid F hm]
    ring)
  have hh : Extremal t K μ w := ⟨hw,fun a b ha hb => hk _ ha _ hb⟩
  obtain ⟨z,hz,ht,ha⟩ := align_y hh.1
  refine ⟨_,hh.phase hz,ht,le_antisymm ?_ (window_ordinate (hh.1.phase hz) F x)⟩
  rw [he,window_rotate hz]
  exact hl.trans (sub_le_sub (mul_le_mul_of_nonneg_left ha hx.le) le_rfl)

end XY.Square.Pulse
