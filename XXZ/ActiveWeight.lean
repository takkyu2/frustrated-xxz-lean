module

public import XXZ.EdgeCone

/-!
# Dynamic mass with the stationary atom removed, for both admissible signs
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

def live (t K μ : ℝ) (A : Spot) (ω : State) :=
  size t K μ ω A - residue t K μ A ω

theorem live_le (hw : Minimizes t K μ ω) (ha : PatchOp A) :
    live t K μ A ω ≤ size t K μ ω A := sub_le_self _ (residue_bounds hw ha).1

theorem live_nn (hw : Minimizes t K μ ω) (ha : PatchOp A) :
    0 ≤ live t K μ A ω := sub_nonneg.mpr (residue_bounds hw ha).2

theorem live_bounded (t K μ : ℝ) (ha : PatchOp A) : Bounded t K μ (live t K μ A) := by
  have hh : ContinuousOn (fun ω => size t K μ ω A) {ω | Minimizes t K μ ω} :=
    measure_cont (ha.adj.times ha) _ _ _
  obtain ⟨C,hC⟩ := Bounded.cont hh
  refine ⟨C,fun ω hw => ?_⟩
  rw [abs_of_nonneg (live_nn hw ha)]
  exact (live_le hw ha).trans (abs_le.mp (hC _ hw)).2

theorem parallel_score (hs : Score t K μ V) : Parallel t K μ V :=
  ⟨0,0,0,V,hs,fun _ _ => by simp [densityEnergy]⟩

theorem positive (t K μ : ℝ) (ha : Drive true A) : Can t K μ (live t K μ A) := by
  have h (n) : Score t K μ (fun ω => size t K μ ω A - rest t K μ A n ω) := by
    simpa using sign_score ha t K μ n
  refine ⟨live_bounded t K μ ha.patch,_,fun n =>
    Closure.base (parallel_score (h n)) (Bounded.cont (h n).cont),?_,?_⟩
  · intro ω hω i j hij
    exact sub_le_sub_left (rest_mono hω ha.patch (show i ≤ j from hij)) _
  exact fun ω hω => (residue_limit hω ha.patch).const_sub _

theorem negative (t K μ : ℝ) (ha : Drive false A) :
    Can t K μ (fun ω => -live t K μ A ω) := by
  have h (n) : Score t K μ (fun ω => -(size t K μ ω A - rest t K μ A n ω)) := by
    simpa using sign_score ha t K μ n
  have hb : Bounded t K μ (fun ω => -live t K μ A ω) := by
    simpa using (live_bounded t K μ ha.patch).scale (-1)
  refine Closure.base (H := Down t K μ) ⟨hb,_,fun n => parallel_score (h n),?_,?_⟩ hb
  · intro ω hω i j hij
    exact neg_le_neg (sub_le_sub_left (rest_mono hω ha.patch (show j ≤ i from hij)) _)
  exact fun ω hω => ((residue_limit hω ha.patch).const_sub _).neg

theorem para (hw : Minimizes t K μ ω) (ha : Drive d A) (hb : Drive d B) :
    residue t K μ (A+B) ω + residue t K μ (A-B) ω =
      2 * residue t K μ A ω + 2 * residue t K μ B ω := by
  have hx := ((ha.add hb).realizes hw).add ((ha.sub hb).realizes hw)
  have hy := ((ha.realizes hw).add (ha.realizes hw)).add ((hb.realizes hw).add (hb.realizes hw))
  have hh := full_para t K μ ω A B
  simp only [two_smul] at hh
  have ht := (residue_limit hw (ha.add hb).patch).add (residue_limit hw (ha.sub hb).patch)
  have hu := residue_limit hw ha.patch
  have hv := residue_limit hw hb.patch
  rw [two_mul,two_mul]
  exact tendsto_nhds_unique (ht.congr fun n => hx.low_eq hy hh n) ((hu.add hu).add (hv.add hv))

theorem live_para (hw : Minimizes t K μ ω) (ha : Drive d A) (hb : Drive d B) :
    live t K μ (A+B) ω + live t K μ (A-B) ω =
      2 * live t K μ A ω + 2 * live t K μ B ω := by
  unfold live
  linarith only [para hw ha hb,parallelogram t K μ ω A B]

end Iso

end XY.Square.Pulse
