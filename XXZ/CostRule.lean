module

public import XXZ.BondContact

/-!
# The contact is affine on the face and identical at aligned states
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

theorem contact_cont (t μ : ℝ) :
    ContinuousOn (contact t μ) {ω | Minimizes t (2*t) μ ω} := by
  have hc (d) : ContinuousOn (fun ω => size t (2*t) μ ω (mate 0 (step d)))
      {ω | Minimizes t (2*t) μ ω} :=
    measure_cont ((mate_drive ..).patch.adj.times (mate_drive ..).patch) t (2*t) μ
  unfold contact
  exact (continuousOn_const.mul (continuousOn_finsetSum _ fun d _ => hc d)).add
    (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.mul continuous_rho.continuousOn)))

theorem contact_mid (t μ : ℝ) : Midpoint t (2*t) μ (contact t μ) := by
  intro ω η ξ hw he hx hm
  have hh (d) : size t (2*t) μ ω (mate 0 (step d)) =
      (size t (2*t) μ η (mate 0 (step d))+size t (2*t) μ ξ (mate 0 (step d)))/2 := by
    have hp := (mate_drive 0 (step d)).patch
    unfold size dot
    linarith only [measure_mid hw he hx hm (hp.adj.times hp)]
  simp only [contact,Fintype.sum_bool,hh,density_middle hm]
  ring

theorem contact_circle (h : AlignedState t (2*t) μ η) : Circular η (contact t μ) := by
  have hh (d) : Circular η (fun ω => size t (2*t) μ ω (mate 0 (step d))) :=
    ((Spin.letter_pair 0 true).plus (Spin.letter_pair (step d) true)).mass h
  have hd : Circular η rho := by
    intro z hz
    rw [density_turn hz,turnY,density_turn (by simp),← add_mul,norm_eq hz,one_mul]
  unfold contact
  simp only [Fintype.sum_bool]
  exact (((hh true).add (hh false)).scale _).add
    (((Circular.constant _).sub (hd.scale _)).scale _)

theorem contact_eq (hr : Region t (2*t) μ) (hw : AlignedState t (2*t) μ ω)
    (hη : Minimizes t (2*t) μ η) (hm : transverse η = M t (2*t) μ) :
    contact t μ (turnY ω) = contact t μ (turnY η) := by
  have he (θ) (h : Minimizes t (2*t) μ θ) (d) :
      size t (2*t) μ θ (mate 0 (step d)) + size t (2*t) μ θ (diff true 0 (step d)) = 4 := by
    rw [mate,diff,parallelogram,size_exciter h,size_exciter h]
    norm_num
  have hh (d) : size t (2*t) μ (turnY ω) (mate 0 (step d)) =
      size t (2*t) μ (turnY η) (mate 0 (step d)) := by
    linarith only [he _ (turn_min hw.minimum) d,he _ (turn_min hη) d,
      transverse_size hr hw hη hm 0 (step d)]
  have hd := fixed hr.pos hr.upper hr.lower (turn_min hη) _ (turn_min hw.minimum)
  simp only [contact,hh,hd]

end Iso

end XY.Square.Pulse
