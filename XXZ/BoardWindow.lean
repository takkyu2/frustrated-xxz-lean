module

public import XXZ.BoardPath

/-!
# Taking the infinite checkerboard window with a uniform infrared remainder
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


theorem window (ht : 0 ≤ t) (hk : 0 < K) (S : Finset Cell) :
    Test t K (fun ω => -checkerWindow ω S) := by
  have hh := Test.sum (V := fun i : S => fun ω => ∑ j : S, -checkerCorr ω i j) univ
    (fun i _ => Test.sum (V := fun j : S => fun ω => -checkerCorr ω i j) univ
      (fun _ _ => pair_test ht hk _ _))
  apply (hh.scale (by positivity : (0:ℝ) ≤ ((S.card : ℝ)^2)⁻¹)).congr
  intro ω _
  simp only [checkerWindow,sum_neg_distrib,div_eq_inv_mul,mul_neg]

theorem negative_bz (ht : 0 ≤ t) (hk : 0 < K) :
    Test t K (fun ω => -bz ω) := by
  apply Test.uniform
  intro ε he
  obtain ⟨L,hL⟩ := ((Instrument.cost_tends (3*Real.sqrt (4*t/K))).eventually (gt_mem_nhds he)).exists
  refine ⟨_,window ht hk (square L),fun ω h => ?_⟩
  rw [neg_sub_neg,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (bz_window h.1 (square L) univ_nonempty.map))]
  exact (Instrument.checker_error ht hk h L).trans hL.le

theorem signed_support (ht : 0 ≤ t) (hk : 2*t < K) :
    Ray.Envelope (support t K (fun ω => -bz ω)) :=
  (negative_bz ht (by linarith : 0 < K)).envelope ht hk

end Axis

end XY.Square.Pulse
