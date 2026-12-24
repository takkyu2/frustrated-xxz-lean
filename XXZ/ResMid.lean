module

public import XXZ.ResAdd
public import XXZ.Grade
public import XXZ.Balance

/-!
# Stationary gradient weights are affine and their sum is neutral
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

variable {η ξ : State} {x y : Cell}

theorem measure_mid (hw : Minimizes t K μ ω) (he : Minimizes t K μ η)
    (hf : Minimizes t K μ ξ) (hm : Mid ω η ξ) (ha : PatchOp A) :
    measureAt t K μ ω A + measureAt t K μ ω A =
      measureAt t K μ η A + measureAt t K μ ξ A := by
  suffices ∀ z : ℂ, measureAt t K μ ω (z • A) + measureAt t K μ ω (z • A) =
      measureAt t K μ η (z • A) + measureAt t K μ ξ (z • A) by simpa using this 1
  induction ha with
  | atom u =>
    intro z
    unfold measureAt localMean
    simp only [LinearMap.comp_apply,LinearMap.restrictScalars_apply,map_smul,orbit_atWord,
      (sensor_spec hw).2 z u,(sensor_spec he).2 z u,(sensor_spec hf).2 z u]
    rw [← Complex.add_re,← Complex.add_re,← mul_add,← mul_add,hm u]
    congr 2
    ring
  | plus _ _ ha hb =>
    intro z
    simp only [smul_add,map_add]
    linarith only [ha z,hb z]
  | scale _ c ha =>
    intro z
    rw [smul_smul]; exact ha _

theorem residue_mid (hw : Minimizes t K μ ω) (he : Minimizes t K μ η)
    (hf : Minimizes t K μ ξ) (hm : Mid ω η ξ) (ha : Drive d A) :
    residue t K μ A ω = (residue t K μ A η + residue t K μ A ξ)/2 := by
  have hh : full t K μ ω A + full t K μ ω A = full t K μ η A + full t K μ ξ A :=
    LinearMap.ext fun p => measure_mid hw he hf hm (ha.patch.adj.times (ha.patch.act _ _ _ p))
  have h1 := residue_limit hw ha.patch
  have h2 := (residue_limit he ha.patch).add (residue_limit hf ha.patch)
  have hu := tendsto_nhds_unique (h1.add h1) (h2.congr fun n =>
    ((ha.realizes he).add (ha.realizes hf)).low_eq
      ((ha.realizes hw).add (ha.realizes hw)) hh.symm n)
  linarith only [hu]

theorem full_para (t K μ : ℝ) (ω : State) (A B : Spot) :
    full t K μ ω (A+B) + full t K μ ω (A-B) =
      2 • full t K μ ω A + 2 • full t K μ ω B := by
  apply LinearMap.ext
  intro p
  simp only [two_smul,LinearMap.add_apply,full_eq,map_add,map_sub,star_add,star_sub,
    mul_add,add_mul,mul_sub,sub_mul]
  ring

theorem diff_drive (d : Bool) (x y : Cell) : Drive d (diff d x y) :=
  (drive d x).sub (drive d y)

theorem diff_full (t K μ : ℝ) (ω : State) (x y : Cell) :
    full t K μ ω (diff true x y) + full t K μ ω (diff false x y) =
      2 • full t K μ ω (letter x false-letter y false) +
      2 • full t K μ ω (letter x true-letter y true) := by
  have he : diff true x y = (letter x false-letter y false)+(letter x true-letter y true) := by
    simp only [diff,exciter,ite_true]; abel
  have hh : diff false x y = (letter x false-letter y false)-(letter x true-letter y true) := by
    simp only [diff,exciter,Bool.false_eq_true,ite_false]; abel
  rw [he,hh,full_para]

theorem diff_residue (hw : Minimizes t K μ ω) (hv : Minimizes t K μ η)
    (ha : Selection.Agrees ω η) (x y : Cell) :
    residue t K μ (diff true x y) ω + residue t K μ (diff false x y) ω =
      residue t K μ (diff true x y) η + residue t K μ (diff false x y) η := by
  have hf : full t K μ ω (diff true x y) + full t K μ ω (diff false x y) =
      full t K μ η (diff true x y) + full t K μ η (diff false x y) := by
    have hu (b) := ((Grade.single x b).sub (Grade.single y b)).full_same hw hv ha
    rw [diff_full,diff_full,hu,hu]
  have hh (θ) (h : Minimizes t K μ θ) := (residue_limit h (diff_drive true x y).patch).add
    (residue_limit h (diff_drive false x y).patch)
  have hg (θ) (h : Minimizes t K μ θ) := ((diff_drive true x y).realizes h).add
    ((diff_drive false x y).realizes h)
  exact tendsto_nhds_unique ((hh _ hw).congr fun n => (hg _ hw).low_eq (hg _ hv) hf n) (hh _ hv)


end XY.Square.Pulse
