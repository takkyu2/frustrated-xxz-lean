module

public import XXZ.ThermalPair

/-!
# Uniform comparison between local covariance and pair covariances
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper.Generating


open Finset
variable {X : Type} [DecidableEq X] (w v : Word X)

def distance (m : Table X) :=
  ‖m (w++v) - m w * m v‖

def links (m : Table X) :=
  ∑ a ∈ w.toFinset, ∑ b ∈ v.toFinset, ‖m [a,b] - m [a] * m [b]‖

theorem positive {m : Table X} (h : StableTable m) (hd : 0 < distance w v m) :
    0 < links w v m := by
  by_contra! he
  apply hd.ne'
  rw [distance,norm_eq_zero,sub_eq_zero]
  apply factor h
  intro a ha b hb
  have hh : ‖m [a,b] - m [a] * m [b]‖ ≤ links w v m :=
    (single_le_sum (f := fun b => ‖m [a,b] - m [a] * m [b]‖)
      (fun _ _ => norm_nonneg _) (List.mem_toFinset.mpr hb)).trans
    (single_le_sum (f := fun a => ∑ b ∈ v.toFinset, ‖m [a,b] - m [a] * m [b]‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (List.mem_toFinset.mpr ha))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (hh.trans he))

theorem comparison {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : Table X, StableTable m → (∀ u, ‖m u‖ ≤ 1) →
      distance w v m ≤ ε + C * links w v m := by
  let S := {m : Table X | StableTable m ∧ (∀ u, ‖m u‖ ≤ 1) ∧ ε ≤ distance w v m}
  have hs : IsCompact S := by
    have hc : IsCompact {m : Table X | ∀ u, ‖m u‖ ≤ 1} := by
      have he : {m : Table X | ∀ u, ‖m u‖ ≤ 1} =
          Set.univ.pi (fun _ => Metric.closedBall (0:ℂ) 1) := by
        ext m; simp [Set.mem_pi,Metric.mem_closedBall]
      rw [he]
      exact isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
    exact (hc.inter_right (isClosed_le continuous_const (show Continuous (distance w v) by
      unfold distance; fun_prop))).inter_left closed
  by_cases he : S.Nonempty
  · have hl : Continuous (links w v) := by unfold links; fun_prop
    obtain ⟨m,hm,hm'⟩ := hs.exists_isMinOn he hl.continuousOn
    have hp := positive w v hm.1 (hε.trans_le hm.2.2)
    refine ⟨2 / links w v m,by positivity,?_⟩
    intro n hn hb
    have hq : 0 ≤ links w v n := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
    rcases le_total (distance w v n) ε with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    have ht : links w v m ≤ links w v n := hm' (show n ∈ S from ⟨hn,hb,h⟩)
    have hd : distance w v n ≤ 2 := by
      unfold distance
      apply (norm_sub_le ..).trans
      rw [norm_mul]
      exact (add_le_add (hb _) (mul_le_mul (hb _) (hb _) (norm_nonneg _) zero_le_one)).trans_eq
        (by norm_num)
    refine hd.trans (le_add_of_nonneg_of_le hε.le ?_)
    conv_lhs => rw [← div_mul_cancel₀ (2:ℝ) hp.ne']
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  refine ⟨0,le_rfl,fun m hm hb => ?_⟩
  rw [zero_mul,add_zero]
  exact le_of_not_ge fun hd => he ⟨m,hm,hb,hd⟩

end XY.Square.Upper.Generating
