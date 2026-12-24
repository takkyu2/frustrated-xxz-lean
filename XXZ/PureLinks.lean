module

public import XXZ.LagTest
public import XXZ.FarSilent

/-!
# Uniform real-source representation of maximal states in the closed plane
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

open Upper.Generating

variable {q : Box t K μ} {s : Series t K μ η}

theorem at_top_aligned (ht : 0 < t) (hk : |K| ≤ 2*t) (hw : Minimizes t K μ ω)
    (he : transverse ω = M t K μ) : AlignedState t K μ ω := by
  obtain ⟨η,hη,hv⟩ := aligned_max ht K μ
  rwa [show ω = η from Upper.maximizer_unique ht hk ⟨hw,he⟩ ⟨hη.minimum,hv⟩]

theorem PureField.stable (hq : PureField q) (ht : 0 < t) (hk : |K| ≤ 2*t) :
    Upper.Law q.v := by
  obtain ⟨E,_,hg⟩ := hq
  exact Upper.source_law ht.le hk q.field hg

theorem PureField.table (hq : PureField q) (ht : 0 < t) (hk : |K| ≤ 2*t)
    {X : Type} (f : X → Cell) : StableTable (fun w => q.state (relabel f w)) := by
  have hs := channel_spec (project q.L ∘ f) (hq.stable ht hk) q.real (Upper.Flow.one _)
  have he : channel (project q.L ∘ f) q.v 1 =
      fun w v => q.state (relabel f (w ++ v)) := by
    funext w v
    simp [channel,Box.state,inBox,pureMoments,relabel_comp,relabel_append,wordOp_append]
  rw [he] at hs
  exact ⟨hs.unit,fun u => hs.real [] u,hs.control⟩

theorem stable_words (hs : ∀ i, PureField (s.p i)) (ht : 0 < t) (hk : |K| ≤ 2*t)
    (x : Cell) : StableTable (twin η x) := by
  have he : Continuous (fun v : State => twin v x) := by unfold twin; fun_prop
  exact Upper.Generating.closed.mem_of_tendsto ((he.tendsto _).comp s.tends)
    (Eventually.of_forall fun n => (hs n).table ht hk (position x))

theorem PureField.cross (hq : PureField q) (ht : 0 < t) (hk : |K| ≤ 2*t)
    (a b : Cell × Bool) :
    ‖q.state [a,b] - q.state [a] * q.state [b]‖ ≤
      (br (Selection.act q (exciter false a.1) 0) (Selection.act q (exciter false b.1) 0)).re := by
  have hh := channel_single (project q.L) (hq.stable ht hk) q.real (Upper.Flow.one _) a b
  simp only [channel,relabel_nil,wordOp_nil,mul_one,one_mul] at hh
  rw [← wordOp_append,← relabel_append] at hh
  rw [norm_sub_rev]
  have he (i) : exciter false i q.L 0 = Upper.skew (project q.L i) := by
    simp [exciter,letter,shiftMap,Upper.skew_eq]
  rw [Selection.act,Selection.act,br_adj,mulVec_mulVec,br_ev,he,he,Upper.skew_adj,neg_mul,ev_neg]
  rw [Upper.corrY,Upper.cov,Upper.skew_ev q.real,zero_mul,zero_sub,mul_one] at hh
  exact hh

theorem pair_control (hs : ∀ i, PureField (s.p i)) (ht : 0 < t) (hk : |K| ≤ 2*t)
    (hw : Minimizes t K μ η) (a b : Cell × Bool) :
    ‖η [a,b] - η [a] * η [b]‖ ≤ dot t K μ η (exciter false a.1) (exciter false b.1) := by
  have he := tendsto_pi_nhds.mp s.tends
  exact le_of_tendsto_of_tendsto (((he [a,b]).sub ((he [a]).mul (he [b]))).norm)
    (s.overlap hw (drive false _).patch (drive false _).patch (fun _ => 0))
    (Eventually.of_forall fun n => (hs n).cross ht hk a b)

end Iso

end XY.Square.Pulse
