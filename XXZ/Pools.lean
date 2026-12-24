module

public import XXZ.DensitySignal

/-!
# Finite mixtures and occupation contrasts on the physical torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder


open Pulse Expansion
variable {L : ℕ} {X : Type} [Fintype X]

def gradient (m : Table (Site L)) (b : Bool) (x : Site L) :=
  XY.pair m x x - XY.pair m (x + project L (step b)) (x + project L (step b))

def contrastSize (b : Bool) (m : Table (Site L)) :=
  (∑ i, |gradient m b i|) / volume L

theorem gradient_le {m : Table (Site L)} (hm : m ∈ ensembles (Site L)) (b : Bool) (x) :
    |gradient m b x| ≤ 2 :=
  (abs_sub ..).trans ((add_le_add
    ((Complex.abs_re_le_norm _).trans (ensemble_bound hm _))
    ((Complex.abs_re_le_norm _).trans (ensemble_bound hm _))).trans_eq (by norm_num))

theorem contrast_le {m : Table (Site L)} (hm : m ∈ ensembles (Site L)) (b : Bool) :
    contrastSize b m ≤ 2 := by
  rw [contrastSize,div_le_iff₀ (volume_pos L)]
  simpa [volume,mul_comm] using sum_le_sum (s := univ) fun i _ => gradient_le hm b i

structure Pool (L : ℕ) where
  ι : Type
  [fin : Fintype ι]
  m : ι → Table (Site L)
  mem : ∀ i, m i ∈ ensembles (Site L)
  p : ι → ℝ
  nn : ∀ i, 0 ≤ p i
  unit : ∑ i, p i = 1

attribute [instance] Pool.fin

def Pool.mix (P : Pool L) := ∑ i, P.p i • P.m i

theorem Pool.closed (P : Pool L) : P.mix ∈ ensembles (Site L) :=
  convex_closedConvexHull.sum_mem (fun i _ => P.nn i) P.unit (fun i _ => P.mem i)

theorem Pool.single (L : ℕ) : Nonempty (Pool L) := by
  obtain ⟨ψ,hψ⟩ := unit_nonempty (Site L)
  exact ⟨⟨Unit,fun _ => pureMoments ψ,fun _ => pure_ensemble hψ,
    fun _ => 1,fun _ => zero_le_one,by simp⟩⟩

def Pays (L : ℕ) (b : Bool) (r : ℝ) :=
  {m : Table (Site L) | ∃ P : Pool L, m = P.mix ∧ r ≤ ∑ i, P.p i * contrastSize b (P.m i)}

theorem pays_of_family {ι : Type} [Fintype ι] (v : ι → Wave X)
    (hv : ∑ i, mass (v i) = 1) (f : Site L → X) (hf : Function.Injective f)
    {b : Bool} {r : ℝ}
    (h : r * volume L ≤ ∑ i, ∑ j,
      |XY.pair (pureMoments (v i)) (f j) (f j) -
        XY.pair (pureMoments (v i)) (f (j + project L (step b))) (f (j + project L (step b)))|) :
    (fun w => family v (relabel f w)) ∈ Pays L b r := by
  choose u hu he using fun i => pure_normalize (v i)
  let m := fun i (w : Word (Site L)) => pureMoments (u i) (relabel f w)
  let P : Pool L := ⟨ι,m,fun i => pure_restrict ⟨f,hf⟩ _ (hu i),
    fun i => mass (v i),fun i => mass_nonneg _,hv⟩
  refine ⟨P,?_,?_⟩
  · funext w
    change family v (relabel f w) = (∑ i, mass (v i) • m i) w
    simp only [family,Finset.sum_apply,he,Pi.smul_apply,m]
  change r ≤ ∑ i, mass (v i) * contrastSize b (m i)
  simp only [contrastSize,← mul_div_assoc,← sum_div]
  rw [le_div_iff₀ (volume_pos L)]
  apply h.trans
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  simp only [XY.pair,he,Pi.smul_apply,Complex.real_smul,Complex.re_ofReal_mul,← mul_sub,abs_mul,
    abs_of_nonneg (mass_nonneg _)]
  exact le_rfl

end XY.Square.Selection
