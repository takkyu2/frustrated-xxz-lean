module

public import XXZ.Duhamel

/-!
# Controlling both the conjugated Hamiltonian and the basis velocity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X} {a b : ℝ} {d e : ℕ}

open intervalIntegral

theorem Tame.integrate {f : ℝ → Op X} (hc : Continuous f)
    (h : ∀ u ∈ Set.Icc (0:ℝ) 1, Tame a (f u))
    {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Tame a (∫ u in (0:ℝ)..r, f u) := by
  have ha := (h r hr).1
  refine ⟨ha,?_⟩
  intro T c hn ht
  rw [← T.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  have hu (u : ℝ) (hm : u ∈ Set.uIoc 0 r) : ‖T (f u)‖ ≤ a*c := by
    rw [Set.uIoc_of_le hr.1] at hm
    exact (h u ⟨hm.1.le,hm.2.trans hr.2⟩).2 T c hn ht
  apply (norm_integral_le_of_norm_le_const hu).trans
  rw [sub_zero,abs_of_nonneg hr.1]
  exact mul_le_of_le_one_right (mul_nonneg ha hn) hr.2

theorem Budget.arc_tame (ha : Budget d a A) (hb : Budget d b B)
    (he : 16*d*a ≤ 1) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Tame (2*(((d:ℝ)+1)*b)) (arc A B A u) := by
  have hh : Budget d a (u • A) := by
    have hv := ha.scale (u : ℂ)
    rw [Complex.coe_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1] at hv
    exact hv.mono le_rfl (mul_le_of_le_one_left ha.1 hu.2)
  rw [arc,smul_neg]
  exact hh.conjugate hb he

theorem arc_sub (A B : Op X) (v : ℝ) :
    arc A B A v - B = ∫ u in (0:ℝ)..v, arc A (adOp A B) A u := by
  have hh := integral_eq_sub_of_hasDerivAt (fun u _ => arc_deriv A B A u)
    ((continuous_arc _ _ _).intervalIntegrable (0:ℝ) v)
  rw [adOp,hh,show arc A B A 0 = B by simp [arc]]

theorem arc_linear (h : ∀ u ∈ Set.Icc (0:ℝ) 1, Tame a (arc A (adOp A B) A u))
    (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) : Tame a (arc A B A v - B) := by
  rw [arc_sub]
  exact Tame.integrate (continuous_arc _ _ _) h hv

theorem arc_quadratic (h : ∀ u ∈ Set.Icc (0:ℝ) 1,
    Tame a (arc A (adOp A (adOp A B)) A u))
    (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    Tame a (arc A B A v - B - v • adOp A B) := by
  have hh := Tame.integrate ((continuous_arc A (adOp A B) A).sub continuous_const)
    (arc_linear h) hv
  simp only [Pi.sub_apply] at hh
  rw [integral_sub ((continuous_arc _ _ _).intervalIntegrable _ _) intervalIntegrable_const,
    integral_const,sub_zero,← arc_sub] at hh
  exact hh

theorem turn_bound (ha : Budget d a A) (hb : Budget d b (adOp A (adOp A B)))
    (he : 16*d*a ≤ 1) :
    Tame (2*(((d:ℝ)+1)*b)) (turn A B A - B - (1/2:ℝ) • adOp A B) := by
  have h := arc_quadratic (ha.arc_tame hb he)
  have hc : Continuous (fun u => arc A B A u - B) := (continuous_arc A B A).sub continuous_const
  have hl : Continuous (fun u : ℝ => u • adOp A B) := by fun_prop
  have hh := Tame.integrate (hc.sub hl) h (Set.right_mem_Icc.mpr zero_le_one)
  change Tame _ (∫ u in (0:ℝ)..1, (arc A B A u - B) - u • adOp A B) at hh
  rw [integral_sub (hc.intervalIntegrable _ _) (hl.intervalIntegrable _ _),
    integral_sub ((continuous_arc _ _ _).intervalIntegrable _ _) intervalIntegrable_const,
    integral_const,intervalIntegral.integral_smul_const,integral_id] at hh
  simpa only [turn,sub_zero,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),one_smul] using hh

theorem cubic (ha : Budget d a A) (hb : Budget d b (adOp A (adOp A (adOp A B))))
    (he : 16*d*a ≤ 1) :
    Tame (2*(((d:ℝ)+1)*b))
      (exp A * B * exp (-A) - B - adOp A B - (1/2:ℝ) • adOp A (adOp A B)) := by
  have h := turn_bound (B := adOp A B) ha hb he
  rw [show turn A (adOp A B) A = _ from turn_eval A B A] at h
  exact h

end XY.Square.Pulse
