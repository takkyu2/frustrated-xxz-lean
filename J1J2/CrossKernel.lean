module

public import J1J2.Probe

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix
open scoped ComplexOrder

variable {X I : Type} [Fintype X] [Fintype I] {t K g : ℝ}
  {d : Cut X I} {ψ : Wave X} {v : Wave I}

theorem probe_lr (d : Cut X I) (ψ : Wave X) (v : Wave I) (t K : ℝ) (i j : I) :
    probe d ψ v (edgeH t K (d.l i) (d.r j)) =
      -t * (testPair (d.pack ψ) v (ladder i true) (ladder j true) +
            testPair (d.pack ψ) v (ladder i false) (ladder j false)) -
       K * testPair (d.pack ψ) v (spinZ i) (spinZ j) := by
  rw [probe_edge]
  have ha := ((d.act_l i true).mul (d.act_r j false)) ψ
  have hb := ((d.act_l i false).mul (d.act_r j true)) ψ
  have hc := ((d.act_zl i).mul (d.act_zr j)) ψ
  simp only [one_mul,mul_one,Bool.not_false,Bool.not_true] at ha hb hc
  rw [ladder_commute (d.dis i j)] at hb
  simp only [probe,hop,ha,hb,hc,testPair,conjTranspose_neg,Matrix.mul_neg]
  have he (A : Op I) : ev v (-A) = -ev v A := by simp [ev,neg_mulVec]
  rw [he,Complex.neg_re]
  ring

/-- A right spin preserves the nullspace of the packed ground state. -/
def KernelSite (D : Op I) (i : I) :=
  ∀ v, D *ᵥ v = 0 → ∀ b, D *ᵥ (ladder i b *ᵥ v) = 0

theorem probe_across (hp : (d.pack ψ).PosSemidef)
    (ht : 0 ≤ t) (hk : 0 ≤ K) (v : Wave I) (i : I) :
    probe d ψ v (edgeH t K (d.l i) (d.r i)) ≤ 0 := by
  rw [probe_lr]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
    (add_nonneg (testPair_nn hp _ _) (testPair_nn hp _ _))).trans
    (mul_nonneg hk (testPair_nn hp _ _)))

theorem killed (hp : (d.pack ψ).PosSemidef)
    (ht : 0 < t) (hk : 0 ≤ K) {i : I}
    (hz : ∀ v, d.pack ψ *ᵥ v = 0 → probe d ψ v (edgeH t K (d.l i) (d.r i)) = 0) :
    KernelSite (d.pack ψ) i := by
  intro v hv b
  have he := hz _ hv
  rw [probe_lr] at he
  have ht' := testPair_nn hp v (ladder i true)
  have hf' := testPair_nn hp v (ladder i false)
  have hc : testPair (d.pack ψ) v (ladder i true) (ladder i true) +
      testPair (d.pack ψ) v (ladder i false) (ladder i false) ≤ 0 := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [he,mul_nonneg hk (testPair_nn hp v (spinZ i))]
  have hz' : testPair (d.pack ψ) v (ladder i (!b)) (ladder i (!b)) = 0 := by
    cases b <;> simp only [Bool.not_true,Bool.not_false] <;> linarith only [hc,hf',ht']
  rwa [testPair_eq,ladder_adj,Bool.not_not,quadratic_kernel hp] at hz'

theorem probe_bridge (hp : (d.pack ψ).PosSemidef)
    (ht : 0 ≤ t) (hk : 0 ≤ K) (v : Wave I) (i j : I) :
    probe d ψ v (edgeH t K (d.l i) (d.r i)) +
    probe d ψ v (edgeH t K (d.l j) (d.r j)) +
    probe d ψ v (edgeH (-t) K (d.l i) (d.r j)) +
    probe d ψ v (edgeH (-t) K (d.l j) (d.r i)) ≤ 0 := by
  have hL := mul_nonneg ht (testPair_nn hp v (ladder i true - ladder j true))
  have hR := mul_nonneg ht (testPair_nn hp v (ladder i false - ladder j false))
  have hZ := mul_nonneg hk (testPair_nn hp v (spinZ i + spinZ j))
  rw [testPair_sub] at hL hR
  rw [testPair_add] at hZ
  simp only [probe_lr]
  linarith only [hL,hR,hZ]

end FrustratedXXZ
