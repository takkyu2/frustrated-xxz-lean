module

public import XXZ.TimeOrbit
public import XXZ.TimeVar

/-!
# Large imaginary-time clustering of every pair of local words
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Time

open Expansion Finset Set Matrix
open scoped Matrix.Norms.L2Operator

variable {t K μ h E r s y z R D : ℝ} {ω η : State} {u v w : Word Cell}
  {c d : Weights} {F G : ℝ → State} {P Q : TableFlow}

open Upper.Generating Selection Pulse.Iso
variable {q : Box t K μ} {a : Series t K μ η} {L : ℕ}

open Pulse

def errorAt (q : Box t K μ) (n : ℕ) (v : Word Cell) :=
  Real.sqrt (-(Upper.cov q.v (through q n) (atWord v q.L 0)ᴴ (atWord v q.L 0)).re)

theorem compare (hq : PureField q) (hr : Zone t K) (n : ℕ) (hs : duration n ≤ s)
    (u v : Word Cell) :
    ‖q.state u * q.state v - pair q u s v‖ ≤ errorAt q n v := by
  let A := atWord u q.L 0
  let B := atWord v q.L 0
  have hh := shrink q.unit (hq.flow hr (sub_nonneg.mpr hs)) (hq.flow hr (duration_pos n).le)
    (A := A) (word_norm _) B
  rw [Upper.kernel_mul (show q.H.IsHermitian from changed_self ..), sub_add_cancel,
    ← through_eq] at hh
  unfold Upper.cov at hh
  simp only [A,B,atWord,at_zero] at hh
  simp only [errorAt,atWord,at_zero]
  exact hh

theorem errors_tend (ha : ∀ i, PureField (a.p i)) (hr : Zone t K)
    (hw : AlignedState t K μ η) (v : Word Cell) :
    Tendsto (fun p => errorAt (a.p p.2) p.1 v) tailF (𝓝 0) := by
  have ht := cov_limit ha hr hw (PatchOp.atom v).adj (PatchOp.atom v)
  have he := ((Complex.continuous_re.continuousAt.tendsto.comp ht).neg).sqrt
  rw [Complex.zero_re,neg_zero,Real.sqrt_zero] at he
  exact he

theorem decay (ha : ∀ i, PureField (a.p i)) (hr : Zone t K)
    (hw : AlignedState t K μ η) (hp : Approximates a P) (u v : Word Cell) :
    Tendsto (fun s => P u s v) atTop (𝓝 (η u * η v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hh : 0 < ε/2 := by positivity
  have hd := (errors_tend ha hr hw v).eventually (gt_mem_nhds hh)
  by_contra hc
  have hu (n : ℕ) : ∃ r, duration n ≤ r ∧ ε ≤ dist (P u r v) (η u * η v) := by
    by_contra! hn
    exact hc (eventually_atTop.2 ⟨duration n,hn⟩)
  choose f hf hε using hu
  have hk : ∀ᶠ p in iter, ε/2 < errorAt (a.p p.2) p.1 v := by
    apply iter_in.mpr
    refine Eventually.of_forall fun n => ?_
    have hl := (((tendsto_pi_nhds.mp a.tends u).mul (tendsto_pi_nhds.mp a.tends v)).sub
      (hp u v (f n) ((duration_pos n).le.trans (hf n)))).norm
    have hm := hε n
    rw [dist_comm,dist_eq_norm] at hm
    exact (hl.eventually (lt_mem_nhds ((half_lt_self he).trans_le hm))).mono
      fun i hi => hi.trans_le (compare (ha i) hr n (hf n) u v)
  obtain ⟨p,h1,h2⟩ := (hd.and (hk.filter_mono tail_le)).exists
  exact h1.not_ge h2.le

theorem top (ht : 0 < t) (hk : |K| ≤ 2*t) (hw : Minimizes t K μ η)
    (hm : transverse η = M t K μ) : TimeCluster t K μ η := by
  obtain ⟨a,ha⟩ := source_series ht hk hw hm
  obtain ⟨P,hp,hl⟩ := orbit ha ⟨ht,hk⟩
  exact ⟨P,hp,decay ha ⟨ht,hk⟩ (at_top_aligned ht hk hw hm) hl⟩

end Time

end XY.Square
