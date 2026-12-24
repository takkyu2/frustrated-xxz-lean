module

public import XXZ.HeatSeam
public import XXZ.HeatModel

/-!
# Unrestricted integer thermodynamic limit and uniform zero-temperature comparison
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Heat

open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {t K μ β r h : ℝ} {L M N : ℕ}
  {X Y I : Type} [Fintype X] [Fintype Y] {A B H : Op X}

theorem common (t K μ : ℝ) (hβ : 0 < β) (L M : ℕ) :
    |thermalPressure t K μ β L - thermalPressure t K μ β M| ≤ loss t K L + loss t K M := by
  let N := L*M+3*L+3*M+6
  have hl : Multiple N L M := by unfold Multiple N; ring
  have hm : Multiple N M L := by unfold Multiple N; ring
  exact (abs_sub_le _ (thermalPressure t K μ β N) _).trans
    (add_le_add ((abs_sub_comm ..).le.trans (pressure_error hl t K μ hβ))
      (pressure_error hm t K μ hβ))

theorem heat_limit (t K μ : ℝ) (hβ : 0 < β) :
    Tendsto (thermalPressure t K μ β) atTop (𝓝 (heatPressure t K μ β)) := by
  have he : CauchySeq (thermalPressure t K μ β) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0,← prod_atTop_atTop_eq]
    have hv : Tendsto (loss t K) atTop (𝓝 0) := boundary_zero t K
    have hh := (hv.comp (tendsto_fst (g := atTop (α := ℕ)))).add (hv.comp tendsto_snd)
    rw [zero_add] at hh
    apply squeeze_zero (fun _ => dist_nonneg) _ hh
    rintro ⟨i,j⟩
    rw [Real.dist_eq]
    exact common t K μ hβ i j
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete he
  rwa [heatPressure,hp.limUnder_eq]

theorem finite_error (t K μ : ℝ) (hβ : 0 < β) (L : ℕ) :
    |thermalPressure t K μ β L - heatPressure t K μ β| ≤ loss t K L := by
  have hh := le_of_tendsto_of_tendsto
    ((heat_limit t K μ hβ).const_sub (thermalPressure t K μ β L)).abs
    ((boundary_zero t K).const_add (loss t K L)) (Eventually.of_forall (common t K μ hβ L))
  rwa [add_zero] at hh

theorem cold (t K μ : ℝ) (L : ℕ) (hβ : 0 < β) :
    boxPressure t K μ L ≤ thermalPressure t K μ β L ∧
    thermalPressure t K μ β L ≤ boxPressure t K μ L + 1/β := by
  obtain ⟨v,hv⟩ := exists_ground t K μ L
  have hl := volume_pos L
  let A := hamiltonian_hermitian t K μ L
  let e := energy t K μ L v
  obtain ⟨hm,i,hi⟩ := ground_min_mode hv
  have h1 : Real.exp (-β*e) ≤ partition A.eigenvalues β := by
    unfold partition
    exact (show Real.exp (-β*e) = Real.exp (-β*A.eigenvalues i) by rw [hi]).le.trans
      (single_le_sum (f := fun j => Real.exp (-β*A.eigenvalues j)) (fun j _ => (Real.exp_pos _).le) (mem_univ i))
  have h2 : partition A.eigenvalues β ≤ Real.exp (volume L - β*e) := by
    unfold partition
    refine (sum_le_sum (g := fun _ => Real.exp (-β*e)) (fun i _ =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hm i) (by linarith : -β ≤ 0)))).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,sub_eq_add_neg,Real.exp_add,← neg_mul]
    exact mul_le_mul_of_nonneg_right (card_configs _) (Real.exp_pos _).le
  have he := Real.log_le_log (Real.exp_pos _) h1
  have hf := Real.log_le_log (partition_pos _ _) h2
  rw [Real.log_exp] at he hf
  rw [hv.pressure]
  change -e / volume L ≤ Real.log (Z β (hamiltonian t K μ L)) / (β * volume L) ∧
    Real.log (Z β (hamiltonian t K μ L)) / (β * volume L) ≤ -e / volume L + 1/β
  rw [Z_eq A]
  constructor <;> field_simp <;> linarith

theorem cold_limit (t K μ : ℝ) (hβ : 0 < β) :
    pressure t K μ ≤ heatPressure t K μ β ∧ heatPressure t K μ β ≤ pressure t K μ + 1/β := by
  have h := heat_limit t K μ hβ
  have g := box_pressure_limit t K μ
  exact ⟨le_of_tendsto_of_tendsto g h (Eventually.of_forall fun L => (cold t K μ L hβ).1),
    le_of_tendsto_of_tendsto h (g.add_const _) (Eventually.of_forall fun L => (cold t K μ L hβ).2)⟩

theorem cooling (t K μ : ℝ) :
    Tendsto (heatPressure t K μ) atTop (𝓝 (pressure t K μ)) := by
  have he := (eventually_gt_atTop (0:ℝ)).mono fun β hβ => cold_limit t K μ hβ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero,id_eq] using
      (tendsto_const_nhds.div_atTop (a := (1:ℝ)) (tendsto_id (α := ℝ))).const_add (pressure t K μ))
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

end Heat

end XY.Square
