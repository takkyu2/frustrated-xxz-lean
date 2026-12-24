module

public import XXZ.BulkOperator

/-!
# Simultaneous limits of intensive expectations along maximizing families
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


def locals : Submodule ℝ BulkOp where
  carrier := {A | LocalSum A}
  zero_mem' := LocalSum.zero
  add_mem' := fun h k => LocalSum.add h k
  smul_mem' := fun r _ h => LocalSum.real h r

def mean {X : Type} [Fintype X] (m : Table X) (A : Op X) := (moment m A).re

theorem Cap.mean_le {X : Type} [Fintype X] {m : Table X} {A : Op X} {a : ℝ}
    (h : Cap A a) (hm : m ∈ ensembles X) : mean m A ≤ a := by
  have hh : Instrument.Lower (a • (1:Op X) - A) := by
    intro ψ
    change 0 ≤ val ψ _
    rw [val_sub,val_scale,val_one]
    exact sub_nonneg.mpr (h ψ)
  have he := hh.sample hm
  have hu : moment m 1 = 1 := ((show Rep m from ensemble_family hm).word []).trans
    (ensemble_empty hm)
  rw [moment_sub,← Complex.coe_smul,moment_smul,hu,mul_one,Complex.sub_re,
    Complex.ofReal_re] at he
  exact sub_nonneg.mp he

theorem mean_le_norm {X : Type} [Fintype X] {m : Table X}
    (h : m ∈ ensembles X) (A : Op X) : mean m A ≤ ‖A‖ :=
  Cap.mean_le (fun ψ => val_norm ψ A) h

structure Trial (ι : Type) where
  L : ι → ℕ
  m : (i : ι) → Table (Site (L i))
  unit : ∀ i, m i ∈ ensembles (Site (L i))

variable {ι : Type}

def Trial.read (v : Trial ι) (A : BulkOp) (i : ι) :=
  mean (v.m i) (A (v.L i)) / volume (v.L i)

def Trial.loss (v : Trial ι) (G : BulkOp) (i : ι) :=
  crest (G (v.L i)) / volume (v.L i) - v.read G i

def Watches (v : Trial ι) (l : Filter ι) (w : Observer) :=
  ∀ A : BulkOp, LocalSum A → Tendsto (v.read A) l (𝓝 (w A))

variable {v : Trial ι} {l : Filter ι} {u : Ultrafilter ι}
    {w : Observer} {G A B : BulkOp} {d : ℕ} {a : ℝ}

theorem Trial.read_bound (v : Trial ι) (i : ι) (ha : ‖A (v.L i)‖ ≤ a*volume (v.L i)) :
    |v.read A i| ≤ a := by
  rw [Trial.read,abs_div,abs_of_pos (volume_pos _),div_le_iff₀ (volume_pos _)]
  have hh := mean_le_norm (v.unit i) (A (v.L i))
  have hk := mean_le_norm (v.unit i) ((-1:ℝ) • A (v.L i))
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_one,one_mul,mean,← Complex.coe_smul,
    moment_smul,Complex.re_ofReal_mul] at hk
  change -1 * mean (v.m i) (A (v.L i)) ≤ _ at hk
  exact abs_le.mpr ⟨by linarith,hh.trans ha⟩

theorem Trial.loss_nonneg (v : Trial ι) (G : BulkOp) (i : ι) : 0 ≤ v.loss G i := by
  have h := (crest_spec (G (v.L i))).1.mean_le (v.unit i)
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right h (volume_pos _).le)

theorem read_add (v : Trial ι) (A B : BulkOp) (i : ι) :
    v.read (A+B) i = v.read A i + v.read B i := by
  simp only [Trial.read,Pi.add_apply,mean,moment_add,Complex.add_re,add_div]

theorem read_scale (v : Trial ι) (r : ℝ) (A : BulkOp) (i : ι) :
    v.read (r • A) i = r * v.read A i := by
  simp only [Trial.read,Pi.smul_apply,mean,← Complex.coe_smul,moment_smul,Complex.re_ofReal_mul,mul_div_assoc]

theorem observe (v : Trial ι) (u : Ultrafilter ι) : ∃ w, Watches v u w := by
  have ht (A : locals) : ∃ a, Tendsto (v.read A) u (𝓝 a) := by
    obtain ⟨C,_,h⟩ := LocalSum.bound A.property
    have hb : Set.Icc (-C) C ∈ u.map (v.read A) := by
      change ∀ᶠ i in (u : Filter ι), v.read A i ∈ Set.Icc (-C) C
      exact Eventually.of_forall fun i => abs_le.mp (v.read_bound (A := A.val) i (h _))
    obtain ⟨w,_,hw⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hb
    exact ⟨w,hw⟩
  choose F hF using ht
  let f : locals →ₗ[ℝ] ℝ :=
    { toFun := F
      map_add' := by
        intro A B
        refine tendsto_nhds_unique (hF (A+B)) (((hF A).add (hF B)).congr' ?_)
        filter_upwards with i
        exact (read_add v A B i).symm
      map_smul' := by
        intro r A
        refine tendsto_nhds_unique (hF (r • A)) (((hF A).const_mul r).congr' ?_)
        filter_upwards with i
        exact (read_scale v r A i).symm }
  obtain ⟨w,hw⟩ := f.exists_extend
  refine ⟨w,?_⟩
  intro A ha
  change Tendsto (v.read A) u (𝓝 ((w.comp locals.subtype) ⟨A,ha⟩))
  rw [hw]
  exact hF ⟨A,ha⟩

theorem Watches.bounded [l.NeBot] (h : Watches v l w)
    (hb : LocalSum A) (hc : ∀ L, ‖A L‖ ≤ a*volume L) : |w A| ≤ a :=
  le_of_tendsto (h _ hb).abs (Eventually.of_forall fun i => v.read_bound i (hc _))

theorem Watches.budget [l.NeBot] (h : Watches v l w) (hb : ∀ L, Budget d a (A L)) :
    |w A| ≤ a := h.bounded ⟨d,a,hb⟩ fun L => (hb L).bound

end XY.Square.Pulse
