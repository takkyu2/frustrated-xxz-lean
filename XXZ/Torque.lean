module

public import XXZ.LocalSpin

/-!
# Mean current fixed by stationarity and exchange of the coordinate axes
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

variable {X : Type} [Fintype X] {q : Box t K μ} {s : Series t K μ η}
  {h δ : ℝ} {L : ℕ} {φ : Wave (Site L)}

theorem jx_move (e : Equiv.Perm X) (i j : X) : MovesOp e (jx i j) (jx (e i) (e j)) := by
  have hl (i b) : MovesOp e (ladder i b) (ladder (e i) b) := by
    simpa using MovesOp.word e [(i,b)]
  have hx (i) : MovesOp e (sx i) (sx (e i)) := (hl i false).add (hl i true)
  have hz (i) : MovesOp e (sz i) (sz (e i)) :=
    (MovesOp.edge e _ _).sub ((hl i false).mul (hl i true))
  exact ((hx _).mul (hz _)).add ((hz _).mul (hx _))

theorem PureField.axes (hp : PureField q) (hr : Region t K μ) (d : Bool) :
    ev q.v (spinCurrent true d q.L 0) = ev q.v (spinCurrent true (!d) q.L 0) := by
  obtain ⟨E,_,hg⟩ := hp
  have hb : FieldGround t K μ q.h E q.L (move (exchangeAxes q.L) q.v) := by
    refine ⟨(move_mass _ _).trans q.unit,?_,hg.lower⟩
    rw [(move_gap (square_steps _) _ _ _ _ _) _,hg.zero]
    rfl
  have hh := (jx_move (exchangeAxes q.L) 0 (project q.L (step d))).expectation q.v
  rw [show exchangeAxes q.L 0 = 0 from rfl,exchange_step,
    Upper.same_source hr.pos.le hr.bound q.field hb hg] at hh
  simpa only [rotated_at,zero_add] using hh.symm

theorem same_axes (hr : Region t K μ) (hη : Minimizes t K μ η)
    (hm : transverse η = M t K μ) :
    measureAt t K μ η (spinCurrent true true) = measureAt t K μ η (spinCurrent true false) := by
  obtain ⟨s,hs⟩ := pure_series hr hη hm
  have he (d) := s.evaluate hη (spin_current d).second.patch (fun _ => 0)
  exact tendsto_nhds_unique ((he true).congr fun n => congrArg Complex.re
    ((hs n).axes hr true)) (he false)

theorem torque (t μ : ℝ) :
    comm (base t (2*t) μ) (orbit (exciter true 0)) =
    (2*t) • (∑ d, orbit (spinCurrent false d)) - (μ-4*t) • orbit (exciter false 0) := by
  funext L
  simp only [comm_apply,bracket,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,Finset.sum_apply,
    orbit_eq,current_at,ex_true,ex_false,shiftMap,project_zero,add_zero]
  exact comm_all t μ L

theorem mean_torque (hw : Minimizes t (2*t) μ η) :
    (2*t) * (∑ d, measureAt t (2*t) μ η (spinCurrent true d)) =
      (μ-4*t) * measureAt t (2*t) μ η (exciter true 0) := by
  let w := sensor t (2*t) μ (turnY η)
  have hs := (sensor_spec (turn_min hw)).1.fixed _
    ((drive true 0).patch.extensive.scale Complex.I)
  have he {A B : Spot} (h : Spin A B) :
      w (Complex.I • orbit A) = measureAt t (2*t) μ η B := by
    have hh := h.inverse.read (by simp) hw
    rw [measureAt,localMean,LinearMap.comp_apply,LinearMap.restrictScalars_apply,map_smul] at hh
    exact hh
  rw [comm_scale,torque,smul_sub,smul_comm Complex.I (2*t),
    smul_comm Complex.I (μ-4*t),smul_sum,map_sub,map_smul,map_smul,map_sum] at hs
  change (2*t) • (∑ d, w (Complex.I • orbit (spinCurrent false d))) -
    (μ-4*t) • w (Complex.I • orbit (exciter false 0)) = (0:ℝ) at hs
  exact sub_eq_zero.mp (by
    simp only [smul_eq_mul,he (spin_current _),he (Spin.letter_pair 0 false)] at hs
    exact hs)

def larmor (t μ : ℝ) := (μ - 4*t)/(4*t)

theorem current_mean (hr : Region t (2*t) μ) (hη : Minimizes t (2*t) μ η)
    (hm : transverse η = M t (2*t) μ) (e : Bool) :
    measureAt t (2*t) μ η (spinCurrent true e) =
    larmor t μ * measureAt t (2*t) μ η (exciter true 0) := by
  have hh := mean_torque hη
  have he := same_axes hr hη hm
  rw [Fintype.sum_bool,he] at hh
  have ht := hr.pos
  cases e <;> simp only [he,larmor,div_mul_eq_mul_div] <;>
    rw [eq_div_iff (by positivity)] <;> linarith only [hh]


end Iso

end XY.Square.Pulse
