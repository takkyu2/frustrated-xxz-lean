module

public import XXZ.BiWave

/-!
# Factorization of arbitrary local words at long imaginary-time separation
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

open Upper.Generating

def tailU : Ultrafilter (ℕ × ℕ) := Ultrafilter.of iter
abbrev tailF := (tailU : Filter (ℕ × ℕ))
theorem tail_le : tailF ≤ iter := Ultrafilter.of_le _

def tableAt (s : Series t K μ η) (p : ℕ × ℕ) : JointTable Cell :=
  channel (project (s.p p.2).L) (s.p p.2).v (through (s.p p.2) p.1)

theorem table_limit (hs : ∀ i, PureField (s.p i)) (hr : Zone t K) :
    ∃ m, Tendsto (tableAt s) tailF (𝓝 m) ∧ Upper.Generating.Separate m := by
  have hh (p : ℕ × ℕ) := channel_spec (project (s.p p.2).L) ((hs p.2).law hr)
    (s.p p.2).real ((hs p.2).through hr p.1)
  have hu (w v : Word Cell) : ∃ z, Tendsto (fun p => tableAt s p w v) tailF (𝓝 z) := by
    let f := fun p => tableAt s p w v
    have he : ∀ᶠ p in tailF, f p ∈ Metric.closedBall 0 1 :=
      Eventually.of_forall fun p => by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact channel_bound _ ((hs p.2).law hr) ((hs p.2).through hr p.1) w v
    obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) 1).ultrafilter_le_nhds' (tailU.map f) he
    exact ⟨z,hz⟩
  choose m hm using hu
  have hl : Tendsto (tableAt s) tailF (𝓝 m) :=
    tendsto_pi_nhds.mpr (fun w => tendsto_pi_nhds.mpr (hm w))
  refine ⟨m,hl,?_,?_,?_⟩
  · exact tendsto_nhds_unique (hm [] [])
      (tendsto_const_nhds.congr fun p => (hh p).unit.symm)
  · intro w v
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (hm w v))
      (tendsto_const_nhds.congr fun p => ((hh p).real w v).symm)
  intro w v x y hx hy
  exact ge_of_tendsto' ((((split_cont w v x y).continuousAt.tendsto.comp hl).norm.const_mul
    (Upper.spread v.length y 0)).const_mul (Upper.spread w.length x 0))
    fun p => (hh p).control w v x y hx hy

theorem product_limit (hs : ∀ i, PureField (s.p i)) (hr : Zone t K)
    (hw : AlignedState t K μ η) (w v : Word Cell) :
    Tendsto (fun p => tableAt s p w [] * tableAt s p [] v - tableAt s p w v)
      tailF (𝓝 0) := by
  obtain ⟨m,hl,hm⟩ := table_limit hs hr
  have he (w v) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hl w) v
  have hd (w v) := ((he w []).mul (he [] v)).sub (he w v)
  have hf : m w v = m w [] * m [] v := by
    apply hm.factor
    intro a _ b _
    have hg := (gamma_limit hs hr hw a.1 b.1).mono_left tail_le
    have hc := ((hd [a] [b]).norm)
    have hh := le_of_tendsto_of_tendsto hc hg (Eventually.of_forall fun p =>
      channel_single (project (s.p p.2).L) ((hs p.2).law hr) (s.p p.2).real
        ((hs p.2).through hr p.1) a b)
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hh)).symm
  exact sub_eq_zero.mpr hf.symm ▸ hd w v

def CovLimit (s : Series t K μ η) (A B : Spot) :=
  Tendsto (fun p : ℕ × ℕ => Upper.cov (s.p p.2).v (through (s.p p.2) p.1)
    (A (s.p p.2).L 0) (B (s.p p.2).L 0)) tailF (𝓝 0)

theorem cov_atom (hs : ∀ i, PureField (s.p i)) (hr : Zone t K)
    (hw : AlignedState t K μ η) (w v : Word Cell) :
    CovLimit s (atWord w) (atWord v) := by
  apply (product_limit hs hr hw w v).congr
  intro p
  have h : shiftMap (s.p p.2).L 0 = project (s.p p.2).L := by funext x; simp [shiftMap]
  have ht := (hs p.2).through hr p.1
  simp only [tableAt,channel,relabel_nil,wordOp_nil,one_mul,mul_one,ht.left,ht.right,
    Upper.cov,atWord,Expansion.atSite,h]

theorem cov_limit (hs : ∀ i, PureField (s.p i)) (hr : Zone t K)
    (hw : AlignedState t K μ η) (ha : PatchOp A) (hb : PatchOp B) : CovLimit s A B := by
  induction ha with
  | atom w =>
    induction hb with
    | atom v => exact cov_atom hs hr hw w v
    | plus _ _ ih ik =>
      simpa only [CovLimit,Pi.add_apply,Upper.cov_add_right,add_zero] using Tendsto.add ih ik
    | scale _ z ih =>
      unfold CovLimit at *
      simpa only [Pi.smul_apply,one_smul,one_mul,mul_zero] using
        (ih.const_mul z).congr (fun p => by
          simpa only [one_smul,one_mul] using (Upper.cov_smul (s.p p.2).v
            (through (s.p p.2) p.1) (atWord w (s.p p.2).L 0) _ 1 z).symm)
  | plus _ _ ih ik =>
    simpa only [CovLimit,Pi.add_apply,Upper.cov_add_left,add_zero] using Tendsto.add ih ik
  | scale _ z ih =>
    unfold CovLimit at *
    simpa only [Pi.smul_apply,mul_zero] using
      (ih.const_mul z).congr (fun p => by
        simpa only [one_smul,mul_one] using (Upper.cov_smul (s.p p.2).v
          (through (s.p p.2) p.1) _ (B (s.p p.2).L 0) z 1).symm)


end Iso

end XY.Square.Pulse
