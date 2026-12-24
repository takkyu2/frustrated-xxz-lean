module

public import XXZ.LocalScalar

/-!
# Comparison with the positive root of the diagonal law
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Real
variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
variable {v : ι → Wave X} {σ τ : Config X} {m : Table X}

variable {t K μ : ℝ} {η : State} {a : Series t K μ η} {C z r : ℝ}


def gain (m : Table X) (A : Op X) :=
  (moment (Switch.root (Diag.prob m)) A).re - (moment m A).re

theorem gain_sum (m : Table X) (F : ι → Op X) :
    gain m (∑ i, F i) = ∑ i, gain m (F i) := by
  simp only [gain,moment_sum,Complex.re_sum,sum_sub_distrib]

theorem gain_scale (m : Table X) (c : ℝ) (A : Op X) :
    gain m ((c:ℂ) • A) = c * gain m A := by
  simp only [gain,moment_smul,Complex.re_ofReal_mul,mul_sub]

theorem real_adj (h : Rep m) (A : Op X) : (moment m Aᴴ).re = (moment m A).re := by
  obtain ⟨v,rfl⟩ := h
  simp only [moment_family,ev_adjoint,Complex.re_sum,Complex.conj_re]

theorem gain_x (hm : m ∈ ensembles X) (x : X) (b : Bool) :
    gain m (pauliX x) = 2 * gain m (ladder x b) := by
  have hx {n : Table X} (h : Rep n) :
      (moment n (pauliX x)).re = 2 * (moment n (ladder x b)).re := by
    have he := real_adj h (ladder x false)
    rw [ladder_adj,Bool.not_false] at he
    cases b <;> rw [pauliX,moment_add,Complex.add_re,he,two_mul]
  rw [gain,hx (ensemble_family hm),hx (ensemble_family (Switch.root_mem (Switch.prob_law hm))),gain,mul_sub]

theorem moment_flip (h : Rep m) (x : X) :
    (moment m (pauliX x)).re = ∑ σ, (Diag.entry m σ (flipPerm x σ)).re := by
  obtain ⟨v,rfl⟩ := h
  have he (i) (σ) : (pauliX x *ᵥ v i) σ = v i (flipPerm x σ) := by
    rw [pauliX,add_mulVec,Pi.add_apply,ladder_apply,ladder_apply]
    change _ = v i (toggle x σ)
    cases h : σ x <;> simp [toggle,h]
  simp only [moment_family,ev,he,Diag.entry_family,Complex.re_sum]
  rw [sum_comm]

def leak (m : Table X) (σ τ : Config X) :=
  Switch.affinityAt (Diag.prob m) σ τ - (Diag.entry m σ τ).re

theorem leak_nn (hm : Rep m) (σ τ) : 0 ≤ leak m σ τ :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans (entry_bound hm σ τ))

theorem gain_flip (hm : m ∈ ensembles X) (x : X) :
    gain m (pauliX x) = ∑ σ, leak m σ (flipPerm x σ) := by
  rw [gain,moment_flip (ensemble_family (Switch.root_mem (Switch.prob_law hm))),moment_flip (ensemble_family hm),
    ← sum_sub_distrib]
  simp only [Switch.root_entry,Complex.ofReal_re,leak]

theorem gain_nn (hm : m ∈ ensembles X) (x : X) (b : Bool) : 0 ≤ gain m (ladder x b) := by
  have he : 0 ≤ gain m (pauliX x) := by
    rw [gain_flip hm]
    exact sum_nonneg fun _ _ => leak_nn (ensemble_family hm) _ _
  rw [gain_x hm x b] at he
  linarith

theorem leak_le (hm : Rep m) (σ τ) : leak m σ τ ≤ fault m σ τ := by
  unfold leak
  rw [← Switch.deviation_product hm,fault]
  have hf := abs_le.mp (Switch.cosine_bound hm σ τ)
  have hu : 0 ≤ Switch.deviation m σ τ ∧ Switch.deviation m σ τ ≤ 2 :=
    ⟨sub_nonneg.mpr hf.2,by unfold Switch.deviation; linarith [hf.1]⟩
  change rad m σ * rad m τ * _ ≤ _ * √(2 * Switch.deviation m σ τ)
  exact mul_le_mul_of_nonneg_left
    (le_sqrt_of_sq_le (by nlinarith only [hu.1,hu.2])) (mul_nonneg (rad_nn ..) (rad_nn ..))

theorem gain_hop [DecidableEq X] (hm : m ∈ ensembles X) (x y : X) :
    |gain m (hop x y)| ≤ ∑ σ, fault m σ (Diag.flip x y σ) := by
  let n := Switch.root (Diag.prob m)
  have hn : Rep n := ensemble_family (Switch.root_mem (Switch.prob_law hm))
  have hr := ensemble_family hm
  have he {k : Table X} (h : Rep k) :
      (moment k (hop x y)).re = pair k x y := by rw [← hop_word,h.word]; rfl
  rw [gain,he hn,he hr]
  by_cases hh : x = y
  · subst y
    have hp : Diag.prob n = Diag.prob m := Switch.prob_root (Switch.prob_law hm)
    rw [← Diag.mean_num hn,← Diag.mean_num hr,Diag.mean,Diag.mean,hp,sub_self,abs_zero]
    exact sum_nonneg fun _ _ => fault_nn ..
  have hi : 2 * |pair n x y - pair m x y| ≤ ∑ σ, fault m σ (Diag.flip x y σ) := by
    rw [← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul,mul_sub,
      Diag.edge_identity hn hh,Diag.edge_identity hr hh,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
    split
    · rw [sub_self,abs_zero]; exact fault_nn ..
    unfold n
    rw [Switch.root_entry,Complex.ofReal_re]
    exact (abs_of_nonneg (leak_nn hr σ (Diag.flip x y σ))).le.trans (leak_le hr _ _)
  exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans hi


end XY.Square.Selection
