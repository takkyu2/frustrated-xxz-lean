module

public import XXZ.WallRows

/-!
# A transfer matrix with a row sum deficit proportional to the number of walls
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def offset (h : ℝ) (v : Coeff ι) (b : ℝ) := ((b:ℂ) + level h v)

def transfer (D : ι → Index ι) (h t : ℝ) (v : Coeff ι) (b : ℝ) :=
  offset h v b • (1 : Mat ι) - shifted D h t v

theorem transfer_eq (D : ι → Index ι) (h t : ℝ) (v : Coeff ι) (b : ℝ) :
    transfer D h t v b =
      diagonal (fun F : Index ι => ((b - h * F.card : ℝ):ℂ)) - rest D h t v := by
  have he : diagonal (fun F : Index ι => ((b - h * F.card : ℝ):ℂ)) =
      (b:ℂ) • (1 : Mat ι) - (h:ℂ) • size ι := by
    ext F G
    by_cases hf : F = G <;> simp [Matrix.sub_apply,Matrix.smul_apply,size,hf]
  rw [he,transfer,offset,add_smul,rest]
  abel

theorem transfer_bound {D : ι → Index ι} {h t b : ℝ} {v : Coeff ι}
    (hr : Regular D) (ht : 0 < t) (hh : 0 < h) (hv : Tame D v) (hf : update D (t/h) v = v)
    (hb : h * Fintype.card ι ≤ b) (F : Index ι) :
    ∑ G, ‖transfer D h t v b F G‖ ≤ b - (h-32*t)*F.card := by
  have hF := (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_univ F) : (F.card:ℝ) ≤ Fintype.card ι) hh.le).trans hb
  rw [transfer_eq]
  simp only [Matrix.sub_apply]
  refine (sum_le_sum fun G _ => norm_sub_le _ _).trans ?_
  rw [sum_add_distrib]
  have he : ∑ G : Index ι, ‖diagonal (fun J : Index ι => ((b - h*J.card:ℝ):ℂ)) F G‖ =
      b-h*F.card := by
    simp only [diagonal_apply,apply_ite norm,norm_zero,Finset.sum_ite_eq,mem_univ,ite_true,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hF)]
  rw [he]
  linarith [row_rest hr ht hh hv hf F]

omit [DecidableEq ι] in
theorem eig_bound {A : Mat ι} {x : Coeff ι} {z : ℂ} {r : ℝ} (hx : x ≠ 0)
    (he : x ᵥ* A = z • x) (hr : ∀ F, x F ≠ 0 → ∑ G, ‖A F G‖ ≤ r) :
    z.re ≤ r := by
  have hn : 0 < ∑ F, ‖x F‖ := by
    obtain ⟨F,hF⟩ := Function.ne_iff.mp hx
    exact sum_pos' (fun _ _ => norm_nonneg _) ⟨F,mem_univ _,norm_pos_iff.mpr hF⟩
  apply Complex.re_le_norm z |>.trans
  apply le_of_mul_le_mul_right _ hn
  rw [Finset.mul_sum]
  have eq (G : Index ι) : ‖z‖ * ‖x G‖ = ‖(x ᵥ* A) G‖ := by
    rw [he,Pi.smul_apply,smul_eq_mul,norm_mul]
  simp only [eq,vecMul_apply,dotProduct,col_apply]
  refine (sum_le_sum fun G _ => norm_sum_le _ _).trans ?_
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro F _
  simp only [norm_mul,← Finset.mul_sum]
  by_cases hf : x F = 0
  · simp [hf]
  rw [mul_comm r]
  exact mul_le_mul_of_nonneg_left (hr F hf) (norm_nonneg _)

end XY.Square.Walls
