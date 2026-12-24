module

public import XXZ.Stack

/-!
# The discrete product limit at fixed volume and fixed time
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open NormedSpace
open scoped Matrix.Norms.Operator

variable {X I : Type} [Fintype X] [Fintype I]

omit [Fintype I] in
theorem prod_first (A : I → Op X) (l : List I) :
    (l.map (fun i => (1 : Op X) + (0:ℝ) • A i)).prod = 1 ∧
    HasDerivAt (fun a : ℝ => (l.map (fun i => 1 + a • A i)).prod)
      (l.map A).sum 0 := by
  induction l with
  | nil => simpa using! (hasDerivAt_const (0:ℝ) (1:Op X))
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    constructor
    · rw [ih.1,zero_smul,add_zero,mul_one]
    · have hv := ih.1
      simp only [zero_smul,add_zero] at hv
      simpa only [hv,zero_smul,add_zero,one_smul,mul_one,one_mul] using!
        (((hasDerivAt_id' (0:ℝ)).smul_const (A i)).const_add (1:Op X)).fun_mul ih.2

theorem block_first (A : I → Op X) :
    block (fun i => 1 + (0:ℝ) • A i) = 1 ∧
    HasDerivAt (fun a : ℝ => block (fun i => 1 + a • A i)) (∑ i, A i) 0 := by
  have he := prod_first A Finset.univ.toList
  simpa only [block,Finset.sum_map_toList] using he

def cycle (A : I → Op X) (G : Op X) (a : ℝ) :=
  block (fun i => 1 + a • A i) * kernel G a

theorem cycle_first (A : I → Op X) (G : Op X) :
    cycle A G 0 = 1 ∧ HasDerivAt (cycle A G) ((∑ i, A i) - G) 0 := by
  obtain ⟨he,hf⟩ := block_first A
  have hv : HasDerivAt (kernel G) (-G) 0 := by
    have ha : kernel G = fun s : ℝ => exp (s • (-G)) := by
      funext s
      simp [kernel,Complex.coe_smul]
    rw [ha]
    simpa using! hasDerivAt_exp_smul_const (-G) (0:ℝ)
  exact ⟨by rw [cycle,he,kernel_zero,mul_one],
    by simpa only [cycle,kernel_zero,he,mul_one,one_mul,sub_eq_add_neg] using! hf.fun_mul hv⟩

theorem cycle_limit (A : I → Op X) (G : Op X) (β : ℝ) :
    Tendsto (fun n : ℕ => cycle A G (β*Disk.dt n)^n)
      atTop (𝓝 (exp (β • ((∑ i, A i) - G)))) := by
  obtain ⟨he,hf⟩ := cycle_first A G
  have hd : HasDerivAt (fun s : ℝ => cycle A G (β*s)) (β • ((∑ i, A i) - G)) 0 := by
    have hg : HasDerivAt (cycle A G) ((∑ i, A i) - G) (β * 0) := by rwa [mul_zero]
    simpa only [Function.comp_def,mul_one] using!
      hg.scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul β)
  exact Disk.product_limit hd (by rw [mul_zero,he])

theorem cycle_norm (ψ : Wave X) (A : I → Op X) (G : Op X) (β : ℝ) :
    Tendsto (fun n : ℕ => ‖ev ψ (cycle A G (β*Disk.dt n)^n)‖)
      atTop (𝓝 ‖ev ψ (exp ((β:ℂ) • ((∑ i, A i) - G)))‖) := by
  have hc : Continuous (fun B : Op X => ev ψ B) := by
    unfold ev Matrix.mulVec dotProduct
    fun_prop
  rw [Complex.coe_smul]
  exact ((hc.tendsto _).comp (cycle_limit A G β)).norm

end XY.Square.Upper
