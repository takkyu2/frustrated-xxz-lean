module

public import XXZ.BoardMag

/-!
# Affine tests and periodic extrema for the longitudinal order parameter
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}


variable {ξ : State}

theorem mag_mid (h : Mid ω η ξ) : mag ω = (mag η + mag ξ)/2 := by
  simp only [mag,signedWord,atPos,h _,block,Complex.real_smul,mul_div_assoc',
    mul_add,sum_add_distrib,← sum_div]
  simp

theorem checker_mid (F : Finset Cell) (h : Mid ω η ξ) :
    checkerWindow ω F = (checkerWindow η F + checkerWindow ξ F)/2 := by
  have he (x y : Cell) : checkerCorr ω x y = (checkerCorr η x y + checkerCorr ξ x y)/2 := by
    rw [← h.eq]
    simp only [checkerCorr,joint,corr,Pi.add_apply,Pi.smul_apply,Complex.add_re,Complex.smul_re,smul_eq_mul]
    ring
  simp only [checkerWindow,he,← sum_div,sum_add_distrib]
  ring

theorem maximum (t K : ℝ) :
    ∃ ω, Pure t K (2*K) 1 ω ∧ ∀ η, PeriodicMin t K (2*K) 1 η → mag η ≤ mag ω := by
  obtain ⟨ξ,hξ⟩ := ti_exists t K (2*K)
  have hc := compact_min t K (2*K) 1
  obtain ⟨η,hη,hmax⟩ := hc.exists_isMaxOn ⟨ξ,periodic_of_min hξ 1⟩ mag_cont.continuousOn
  obtain ⟨ω,hw,he,hp⟩ := peak hc hη mag_cont (fun _ _ _ => mag_mid)
  exact ⟨ω,⟨hw,hp⟩,fun _ h => (hmax h).trans he⟩

theorem shift_min (h : PeriodicMin t K (2*K) 1 ω) (x : Cell) :
    PeriodicMin t K (2*K) 1 (slide plane ω x) := by
  have hr : Repeats 1 (slide plane ω x) := by
    refine ⟨h.1.1.valid.restrict ⟨_,plane.inj x⟩,fun y u => ?_⟩
    change ω (plane.word x (plane.word ((1+3) • y) u)) = _
    rw [plane.comp,add_comm,← plane.comp]
    exact h.1.2 y _
  refine ⟨hr,?_⟩
  have he : cellMean 1 (slide plane ω x) = cellMean 1 ω := by
    funext u
    rw [mean_word,mean_word,← block_translate (fun j => atPos ω u (liftSite 1 j)) (project 1 x)]
    apply congrArg (block 1)
    funext j
    change ω (plane.word x (plane.word (liftSite 1 j) u)) = _
    rw [plane.comp,add_comm]
    exact period h.1 u (by rw [project_add,lifted,lifted])
  rw [he]
  exact h.2

theorem flip_mag (h : Repeats 1 ω) : mag (slide plane ω (step true)) = -mag ω := by
  have he := mag_translate h (step true)
  rw [stagger_step,neg_one_mul] at he
  rw [mag_formula,← he]
  simp only [occAt,atPos,slide,plane.comp]

theorem max_bound (h : PeriodicMin t K (2*K) 1 η)
    (hm : ∀ ξ, PeriodicMin t K (2*K) 1 ξ → mag ξ ≤ a) : |mag η| ≤ a := by
  have he := hm _ (shift_min h (step true))
  rw [flip_mag h.1] at he
  exact abs_le.mpr ⟨neg_le.mp he,hm _ h⟩

end Axis

end XY.Square.Pulse
