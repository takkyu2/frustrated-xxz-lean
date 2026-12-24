module

public import XXZ.SensorForm

/-!
# Phase dependence of the response to charge-one real probes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

open Spectral
variable {z : ℂ} {D E : Spot}

structure Spin (A B : Spot) : Prop where
  first : RealSpot A
  second : RealSpot B
  move : ∀ z : ℂ, ‖z‖ = 1 →
    Turns z A (z.re • A + z.im • (Complex.I • B))

namespace Spin

theorem plus (h : Spin A B) (k : Spin D E) : Spin (A+D) (B+E) := by
  refine ⟨h.first.plus k.first,h.second.plus k.second,fun z hz => ?_⟩
  simpa only [smul_add,add_add_add_comm] using (h.move z hz).plus (k.move z hz)

theorem sub (h : Spin A B) (k : Spin D E) : Spin (A-D) (B-E) := by
  refine ⟨h.first.sub k.first,h.second.sub k.second,fun z hz => ?_⟩
  rw [smul_sub,smul_sub,smul_sub,show ∀ a b c d : Spot, a-b+(c-d) = a+c-(b+d) by intros; abel]
  exact (h.move z hz).sub (k.move z hz)

theorem scale (h : Spin A B) (r : ℝ) : Spin (r • A) (r • B) := by
  refine ⟨h.first.scale r,h.second.scale r,fun z hz => ?_⟩
  rw [smul_comm z.re r,smul_comm Complex.I r,smul_comm z.im r,← smul_add]
  exact (h.move z hz).real _

theorem left (h : Spin A B) (hd : RealSpot D) (hh : ∀ z : ℂ, ‖z‖ = 1 → Turns z D D) :
    Spin (D*A) (D*B) := by
  refine ⟨hd.prod h.first,hd.prod h.second,fun z hz => ?_⟩
  simpa only [mul_add,mul_smul_comm] using (hh z hz).product (h.move z hz)

theorem right (h : Spin A B) (hd : RealSpot D) (hh : ∀ z : ℂ, ‖z‖ = 1 → Turns z D D) :
    Spin (A*D) (B*D) := by
  refine ⟨h.first.prod hd,h.second.prod hd,fun z hz => ?_⟩
  simpa only [add_mul,smul_mul_assoc] using (h.move z hz).product (hh z hz)

theorem letter_pair (i : Cell) (d : Bool) : Spin (exciter d i) (exciter (!d) i) := by
  refine ⟨RealSpot.ex ..,RealSpot.ex ..,fun z _ => ?_⟩
  have ha : Turns z (letter i false) (z • letter i false) := by
    simpa [factor,wordPhase] using Turns.single z i false
  have hb : Turns z (letter i true) (conj z • letter i true) := by
    simpa [factor,wordPhase] using Turns.single z i true
  have h1 : (z.re:ℂ) + z.im * Complex.I = z := Complex.re_add_im z
  have h2 : (z.re:ℂ) - z.im * Complex.I = conj z := by
    simpa [sub_eq_add_neg] using Complex.re_add_im (conj z)
  have h3 (U : Spot) : z.re • U + z.im • (Complex.I • U) = z • U := by
    rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,h1]
  have h4 (U : Spot) : z.re • U - z.im • (Complex.I • U) = conj z • U := by
    rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← sub_smul,h2]
  cases d
  · convert ha.sub hb using 1
    · rfl
    simp only [exciter,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,smul_sub,smul_add]
    rw [← h3,← h4]
    abel
  convert ha.plus hb using 1
  · rfl
  simp only [exciter,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,smul_add,smul_sub]
  rw [← h3,← h4]
  abel

theorem full_turn (h : Spin A B) (hw : AlignedState t K μ ω) (hz : ‖z‖ = 1) :
    full t K μ (phase z ω) A =
      z.re^2 • full t K μ ω A + z.im^2 • full t K μ ω B := by
  rw [(h.move z hz).full_eqn hz hw.minimum,full_split hw h.first h.second]

theorem quarter (h : Spin A B) (hw : AlignedState t K μ ω) :
    full t K μ (turnY ω) A = full t K μ ω B := by
  simpa [turnY] using h.full_turn hw (show ‖-Complex.I‖ = 1 by simp)

end Spin


end Iso

end XY.Square.Pulse
