module

public import XXZ.OrbitCone

/-!
# Convergence of the analytic tests and the neutral agreement criterion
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

theorem offset_envelope {f : ℝ → ℝ} (h : Ray.Envelope f) (k : ℝ) :
    Ray.Envelope (fun x => f x + k) := by
  obtain ⟨A,hd,hb,he⟩ := h
  refine ⟨fun z => A z * Complex.exp (k:ℂ), hd.mul (differentiableOn_const _),?_,?_⟩
  · intro z hz
    rw [norm_mul,Complex.norm_exp,Complex.ofReal_re,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (hb _ hz) (Real.exp_pos _).le
  intro x hx
  rw [norm_mul,Complex.norm_exp,Complex.ofReal_re,he _ hx,Real.exp_add]

theorem Testable.window_test {F : Finset Cell} (ht : 0 < t) (hk : |K| < 2*t)
    (h : Testable t K μ (fun ω => -window ω F)) :
    Ray.Envelope (Ray.cone t K μ (fun η => -window η F)) := by
  obtain ⟨a,c,G,k,hG,hU,hL⟩ := h
  let f (n : ℕ) (ω : State) := G n ω - densityEnergy a 0 c ω
  let g (n : ℕ) (x : ℝ) := score t K μ (f n) x + k
  have hc (n) : ContinuousOn (f n) {ω | Minimizes t K μ ω} :=
    (hG n).cont.sub (continuous_densityEnergy a 0 c).continuousOn
  have he (n) : Ray.Envelope (g n) :=
    offset_envelope ((hG n).test (stays ht hk a 0) c) k
  let r := Ray.cone t K μ (fun η => -window η F)
  have hl (x : ℝ) (hx : 0 < x) : Tendsto (fun n => g n x) atTop (𝓝 (r x)) := by
    rw [tendsto_order]
    constructor
    · intro y hy
      obtain ⟨ω,hω,h0,heq⟩ := aligned_peak t K μ F hx
      have hh := ((hL _ hω h0).sub_const (densityEnergy a 0 c ω)).const_add (x * ordinate ω)
      have hlt : y < x * ordinate ω + (-window ω F + densityEnergy a 0 c ω -
          densityEnergy a 0 c ω) := by simpa [r,heq,sub_eq_add_neg] using hy
      filter_upwards [hh.eventually (lt_mem_nhds hlt)] with n hn
      have hs := score_le (hc n) hω.1 x
      change y < x * ordinate ω + (G n ω + k - densityEnergy a 0 c ω) at hn
      unfold g
      unfold f at hs
      linarith only [hn,hs]
    intro y hy
    filter_upwards [hU _ (half_pos (sub_pos.mpr hy))] with n hn
    obtain ⟨ω,hw,heq,_⟩ := score_max (hc n) x
    have hh := window_ordinate hw F x
    change _ ≤ r x at hh
    unfold g
    rw [heq]
    unfold f
    linarith only [hh,hy,hn ω hw]
  refine Ray.Envelope.limit he hl ?_
  intro R _
  refine ⟨r 1 + 1 + 2*(R+1),?_⟩
  filter_upwards [(hl 1 one_pos).eventually (gt_mem_nhds (lt_add_one _))] with n hn x hx hx'
  have hb := score_sub (hc n) x 1
  have hh : |x-1| ≤ R+1 := abs_le.mpr (by constructor <;> linarith)
  change g n 1 < r 1 + 1 at hn
  unfold g at hn ⊢
  linarith only [hb,hh,hn]

theorem NoGrad.agree (hg : NoGrad t K μ) (ht : 0 < t) (hk : |K| < 2*t) : Agree t K μ :=
  Ray.window_rigid ht hk.le fun L => (hg.test_window (Ray.cut L)).window_test ht hk

theorem center_agreement (ht : 0 < t) (hk : 0 ≤ K) (hu : K < 2*t) :
    Agree t K (2*K) :=
  (noGrad_center ht hk).agree ht (by rwa [abs_of_nonneg hk])

end XY.Square.Pulse
