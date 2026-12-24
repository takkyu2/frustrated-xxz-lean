module

public import XXZ.TileSeam

/-!
# Uniform boundary error for the logarithmic pressure at every positive temperature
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

def loss (t K : ℝ) (L : ℕ) := (8*|t|+4*|K|)/((L:ℝ)+3)

theorem all_cost (h : Multiple N L M) {v : Wave (Site N)} (hv : mass v = 1) (t K μ : ℝ) :
    |(ev v (hamiltonian t K μ N)).re -
      (ev v (copies (tile h) (hamiltonian t K μ L))).re| ≤ volume N * loss t K L := by
  let e (x : Site M) (i : Site L) (a : Bool) :=
    (ev v (edgeOp t K (tile h x i) (tile h x i + project N (step a)))).re -
      (ev v (edgeOp t K (tile h x i) (tile h x (i + project L (step a))))).re
  have he : (ev v (hamiltonian t K μ N)).re -
      (ev v (copies (tile h) (hamiltonian t K μ L))).re = ∑ x, ∑ i, ∑ a, e x i a := by
    rw [local_sum,reindex h,local_sum,copies]
    simp only [extend_sum,extend_loc,ev_sum,Complex.re_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro i _
    simp only [localOp,ev_sub,ev_sum,Complex.sub_re,Complex.re_sum,
      sub_sub_sub_cancel_right,← sum_sub_distrib,e]
  rw [he]
  have hh (x : Site M) : |∑ i, ∑ a, e x i a| ≤ ((L:ℝ)+3)*(8*|t|+4*|K|) := by
    rw [sum_comm]
    refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum fun a _ =>
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ =>
        one_cost (t := t) (K := K) h hv x i a)) ?_)
    simp only [seam_sum,Fintype.sum_bool]
    exact le_of_eq (by ring)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun x _ => hh x).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,vols h,volume_eq L,loss]
  change volume M * _ = _
  field_simp

theorem pressure_error (h : Multiple N L M) (t K μ : ℝ) (hβ : 0 < β) :
    |thermalPressure t K μ β N - thermalPressure t K μ β L| ≤ loss t K L := by
  let A := hamiltonian t K μ N
  let B := copies (tile h) (hamiltonian t K μ L)
  have ha : A.IsHermitian := hamiltonian_hermitian ..
  have hb : B.IsHermitian := copies_self _ (hamiltonian_hermitian ..)
  have hh : |Real.log (Z β A) - Real.log (Z β B)| ≤ β*(volume N * loss t K L) := by
    apply abs_sub_le_iff.mpr
    constructor
    · rw [sub_le_iff_le_add']
      exact compare ha hb hβ fun v hv => by
        have hm := (abs_le.mp (all_cost h hv t K μ)).1
        unfold A B; linarith
    rw [sub_le_iff_le_add']
    exact compare hb ha hβ fun v hv => by
      have hm := (abs_le.mp (all_cost h hv t K μ)).2
      unfold A B; linarith
  have he : Real.log (Z β B) = volume M * Real.log (Z β (hamiltonian t K μ L)) :=
    log_copies (apart h) (card h) (hamiltonian_hermitian ..) β
  have hn := volume_pos N
  have hm := volume_pos M
  have hl := volume_pos L
  rw [he] at hh
  have hy : thermalPressure t K μ β N - thermalPressure t K μ β L =
      (Real.log (Z β A) - volume M * Real.log (Z β (hamiltonian t K μ L))) / (β*volume N) := by
    unfold thermalPressure A Z
    rw [vols h]
    field_simp
  rw [hy,abs_div,abs_of_pos (mul_pos hβ hn),div_le_iff₀ (mul_pos hβ hn)]
  exact hh.trans_eq (by ring)

end Heat

end XY.Square
