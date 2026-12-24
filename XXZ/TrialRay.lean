module

public import XXZ.TiltDiff

/-!
# The limiting comparison is affine at large positive field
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

variable {p q : P} {r R ε : ℝ}

variable {d : Bool}

variable {C : Spot}

variable {η ξ : State} {x y : Cell}

open Selection

def trialRay (t K μ : ℝ) (x : Cell) (n : ℕ) (s : ℝ) :=
  score t K μ (tiltDiff t K μ x n) s

theorem ray_bound (t K μ : ℝ) (x : Cell) (n : ℕ) (s : ℝ) :
    |trialRay t K μ x n s| ≤ |s| * 2 + 8 := by
  obtain ⟨ω,hw,h,_⟩ := score_max (tilt_cont t K μ x n) s
  rw [trialRay,h]
  refine (abs_add_le _ _).trans (add_le_add ?_ (tilt_bound hw x n))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (ordinate_bound hw.1.1) (abs_nonneg _)

theorem Control.uniform (h : Control t K μ c) (ht : 0 < t) (hc : 0 ≤ c)
    (x : Cell) (b : Bool) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ω, Minimizes t K μ ω →
      difference t K μ x (x+step b) n ω ≤ c*(M t K μ-ordinate ω) + ε := by
  let A := diff false x (x+step b)
  have ha : Drive false A := diff_drive _ _ _
  let f (ω) := c*(M t K μ-ordinate ω)
  have hf : Continuous f := continuous_const.mul (continuous_const.sub ordinate_cont)
  have hd : TendstoUniformlyOn (fun n ω => max (rest t K μ A n ω) (f ω)) f atTop
      {ω | Minimizes t K μ ω} := by
    refine Antitone.tendstoUniformlyOn_of_forall_tendsto (min_compact _ _ _)
      (fun n => ?_) (fun ω h _ _ hij => max_le_max_right (f ω) (rest_mono h ha.patch hij))
      hf.continuousOn ?_
    · exact (rest_cont ha t K μ n).sup hf.continuousOn
    intro ω hw
    have hl := (residue_limit hw ha.patch).sup_nhds (tendsto_const_nhds (x := f ω))
    rwa [max_eq_right (show residue t K μ A ω ≤ f ω from h.all ht hc hw x b)] at hl
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hd ε he] with n hn ω hw
  have hh := hn ω hw
  rw [Real.dist_eq,abs_lt] at hh
  have hu := le_max_left (rest t K μ A n ω) (f ω)
  have he' := (rest_bounds hw (mate_drive x (x+step b)).patch n).1
  change rest t K μ A n ω - _ ≤ f ω + ε
  linarith only [hu,hh.1,hh.2,he']

theorem Control.upper (h : Control t K μ c) (ht : 0 < t) (hc : 0 ≤ c)
    (x : Cell) {s : ℝ} (hs : 2*c ≤ s) (he : 0 < ε) :
    ∀ᶠ n in atTop, trialRay t K μ x n s ≤ s*M t K μ + ε := by
  filter_upwards [h.uniform ht hc x true (half_pos he),h.uniform ht hc x false (half_pos he)]
    with n h1 h2
  obtain ⟨ω,hw,hh,_⟩ := score_max (tilt_cont t K μ x n) s
  rw [trialRay,hh,tiltDiff,Fintype.sum_bool]
  linarith only [h1 ω hw,h2 ω hw,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (ordinate_le hw))]

def standing (t K μ : ℝ) (x : Cell) (η : State) :=
  ∑ b : Bool, residue t K μ (diff true x (x+step b)) η

theorem standing_nn (hw : Minimizes t K μ η) (x : Cell) : 0 ≤ standing t K μ x η :=
  sum_nonneg fun _ _ => (residue_bounds hw (diff_drive ..).patch).1

theorem turn_value (h : AlignedState t K μ η) (ht : 0 < t) (x : Cell) :
    Tendsto (fun n => tiltDiff t K μ x n (turnY η)) atTop (𝓝 (standing t K μ x η)) := by
  refine tendsto_finsetSum univ fun b _ => ?_
  let y := x+step b
  have hh := ((turn_silent h ht x).add (turn_silent h ht y)).limit (turn_min h.minimum)
    (mate_drive x y)
  have hl := (residue_limit (turn_min h.minimum) (diff_drive false x y).patch).sub hh
  rw [sub_zero,turn_weight h ht] at hl
  exact hl


end XY.Square.Pulse
