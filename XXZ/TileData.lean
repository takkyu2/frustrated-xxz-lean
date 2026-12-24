module

public import XXZ.Payout

/-!
# The limits of tiled readouts at fixed side length
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}

variable {a : Series t K μ η} {F : ℕ → Spot}
variable {ι : Type} [Fintype ι] {u : κ → Waves a} {r : ℝ}

open Coins
variable {D : ℝ}
variable {s : Scale κ C}

variable {L : ℕ} {g : Site L → Waves a} {l : Scale (Site L) C}
variable {h E : ℝ} {x : Cell} {b : Bool}

theorem image_energy (t K μ : ℝ) {m : Table (Site L)} (hm : m ∈ ensembles (Site L)) :
    densityEnergy t K μ (image m) = total t K μ L m / volume L := by
  have hh : bare t K μ 0 (image m) = total t K μ L m / volume L := by
    refine ensemble_induction hm (fun m => bare t K μ 0 (image m) = total t K μ L m / volume L)
      (isClosed_eq ((bare_cont _ _ _ _).comp (image_cont _)) ?_) ?_ ?_
    · unfold total XY.total XY.pair countPairs joint
      fun_prop
    · intro m hm n hn a b _ _ _
      rw [image_mix,bare_mix,total_convex,hm,hn]
      ring
    intro ψ _
    rw [image_pure,total_pure,bare,averaged_energy,mul_zero,zero_mul,sub_zero]
  simpa [bare] using hh

theorem image_spin (m : Table (Site L)) :
    transverse (image m) =
      (∑ i, (m [(i,false)] + m [(i,true)]).re)/volume L := by
  simp [transverse,image_word,shiftMap,block,Complex.re_sum,sum_add_distrib,
    ← mul_sum,div_eq_inv_mul,mul_add]
  have hp := volume_pos L
  field_simp

theorem Regular.spin (hs : Regular a u s) (hu : Bundle a u C) (L : ℕ) :
    Tendsto (fun p => transverse (image (Selection.tiled s u L p))) iter (𝓝 (transverse η)) := by
  have hh := (hs.mean hu L).div_const (volume L)
  rw [mul_div_cancel_left₀ _ (volume_pos _).ne'] at hh
  refine hh.congr fun p => ?_
  have hr : Rep (family (tests s u p)) := ensemble_family (normalized (hu.tests_unit s p))
  rw [image_spin]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [Selection.tiled,← hr.word,pauliX,moment_add,wordOp_cons]

theorem Bundle.cylinder (hu : Bundle a u C) (s : Scale κ C) (L : ℕ) (w : Word (Site L)) :
    Tendsto (fun p => (Selection.tiled s u L p (cyl w)).re)
      iter (𝓝 (η (relabel (liftSite L) (cyl w))).re) := by
  refine (hu.word s (relabel (liftSite L) (cyl w))).congr fun p => ?_
  simp only [tiled,tile,relabel_comp,cyl_relabel]
  have hv : Rep (family (columns s u p)) := ensemble_family (normalized (hu.columns_unit s p))
  have ht : Rep (family (tests s u p)) := ensemble_family (normalized (hu.tests_unit s p))
  rw [cyl_eval hv,cyl_eval ht,tests,report_diag]
  rfl

theorem Bundle.cylinder_image (hu : Bundle a u C) (s : Scale κ C) (L : ℕ) (w : Word Cell) :
    Tendsto (fun p => (image (Selection.tiled s u L p) (cyl w)).re)
      iter (𝓝 (approx η L (cyl w)).re) := by
  simp only [image_word,approx,sampleBox,block_apply,pull_apply,relabel_comp]
  simp only [block,
    Complex.re_sum,Complex.smul_re,smul_eq_mul]
  refine tendsto_finsetSum _ fun i _ => ?_
  have hh := hu.cylinder s L (relabel (shiftMap L i) w)
  simp only [← cyl_relabel,relabel_comp] at hh
  exact hh.const_mul _

end XY.Square.Selection
