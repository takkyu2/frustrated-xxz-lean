module

public import XXZ.CurrentFace

/-!
# Comparison of current responses after exact cancellation of the contact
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

variable {e : Bool} {f : Curve}

theorem pole_read (ha : Probe d A) (hw : Minimizes t K μ ω) (hv : 0 < v) :
    reply t K μ A v ω = readBank t K μ A (pole v) ω :=
  ((ha.realizes hw).pole_eq hv).symm

theorem entry_mid (ha : Probe false A) (t μ : ℝ) (hv : 0 < v) :
    Midpoint t (2*t) μ (entry t μ A v) := by
  intro ω η ξ hw he hx hm
  simp only [entry,pole_read ha hw hv,pole_read ha he hv,pole_read ha hx hv,
    bank_mid ha (Bank.single hv) _ _ _ hw he hx hm,contact_mid _ _ hw he hx hm]
  ring

theorem entry_circle (ha : Probe false A) (hs : Spin A B) (hη : AlignedState t (2*t) μ η)
    (hv : 0 < v) : Circular η (entry t μ A v) := by
  intro z hz
  have h := hs.bank ha hη (Bank.single hv) z hz
  simp only [entry,pole_read ha (hη.minimum.phase hz) hv,pole_read ha hη.minimum hv,
    pole_read ha (turn_min hη.minimum) hv,contact_circle hη z hz,h]
  ring

theorem current_rule (ht : 0 < t) (μ : ℝ) (e : Bool) (b c : ℝ) (hv : 0 < v) :
    Rule t (2*t) μ (entry t μ (feed t e b c) v) := by
  have ha := feed_probe t e b c
  refine ⟨entry_cont ha.patch _ _ hv,entry_mid ha _ _ hv,current_support ht.le _ _ _ _ hv,?_⟩
  intro x hx ω he hn hm
  by_contra hh
  obtain ⟨d,hd⟩ := detect ht he hn hh
  obtain ⟨f,w,hf,hb,hw,hy⟩ := exposed_profile he.1 hx hd
  exact hy.ne (current_zero ht.le hx.le hv hf hb hw hm).symm

theorem current_pole (hr : Region t (2*t) μ) (hw : AlignedState t (2*t) μ ω)
    (hη : Minimizes t (2*t) μ η) (hm : transverse η = M t (2*t) μ)
    (e : Bool) (b c : ℝ) (hv : 0 < v) :
    readBank t (2*t) μ (feed t e b c) (pole v) (turnY η) ≤
    readBank t (2*t) μ (feed t e b c) (pole v) (turnY ω) := by
  have ha := feed_probe t e b c
  have hc := entry_circle ha ((spin_insert e b c).scale t) (top_aligned hr hη hm) hv
  have hh := (current_rule hr.pos μ e b c hv).compare hr hη hm
    (hc.control hr hη hm) (turn_min hw.minimum)
  rw [entry,entry,contact_eq hr hw hη hm,pole_read ha (turn_min hw.minimum) hv,
    pole_read ha (turn_min hη) hv] at hh
  linarith only [hh]

theorem current_bank (hr : Region t (2*t) μ) (hw : AlignedState t (2*t) μ ω)
    (hη : Minimizes t (2*t) μ η) (hm : transverse η = M t (2*t) μ)
    (e : Bool) (b c : ℝ) (hf : Bank f) :
    readBank t (2*t) μ (feed t e b c) f (turnY η) ≤
    readBank t (2*t) μ (feed t e b c) f (turnY ω) := by
  induction hf with
  | single hv => exact current_pole hr hw hη hm _ _ _ hv
  | scale _ r hr ih =>
    rw [readBank,readBank,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ih hr
  | add _ _ ih ik =>
    rw [readBank,readBank,map_add,map_add]
    exact add_le_add ih ik

theorem current_live (hr : Region t (2*t) μ) (hw : AlignedState t (2*t) μ ω)
    (hη : Minimizes t (2*t) μ η) (hm : transverse η = M t (2*t) μ)
    (e : Bool) (b c : ℝ) :
    live t (2*t) μ (feed t e b c) (turnY η) ≤
    live t (2*t) μ (feed t e b c) (turnY ω) :=
  let ha := (feed_probe t e b c).patch
  le_of_tendsto_of_tendsto (read_limit ha (turn_min hη)) (read_limit ha (turn_min hw.minimum))
    (Eventually.of_forall fun _ => current_bank hr hw hη hm e b c (high_bank _))

end Iso

end XY.Square.Pulse
