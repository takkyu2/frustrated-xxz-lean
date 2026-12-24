module

public import XXZ.Pick

/-!
# One-variable estimates for upper-half-plane stable polynomials
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper

open Polynomial Complex

def Free (p : ℂ[X]) : Prop := ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0

def slope (p : ℂ[X]) (z : ℂ) := (derivative p).eval z / p.eval z

variable {p : ℂ[X]} {k : ℕ} {z w : ℂ}

theorem Free.lower (h : Free p) {a : ℂ} (ha : a ∈ p.roots) : a.im ≤ 0 :=
  le_of_not_gt fun hi => h a hi (mem_roots'.mp ha).2

theorem Free.ne (h : Free p) : p ≠ 0 := by
  intro he
  have hn := h I (by simp)
  simp [he] at hn

theorem Free.sum (_h : Free p) (he : p.eval z ≠ 0) :
    slope p z = (p.roots.map (fun a => 1/(z-a))).sum :=
  (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero he

theorem slope_im (s : Multiset ℂ) (hs : ∀ a ∈ s, a.im ≤ 0)
    (hz : 0 ≤ z.im) : ((s.map fun a => 1/(z-a)).sum).im ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    simp only [Multiset.map_cons,Multiset.sum_cons,add_im]
    refine add_nonpos ?_ (ih hs.2)
    rw [one_div,inv_im,sub_im]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (hs.1.trans hz)))
      (normSq_nonneg _)

theorem Free.anti (h : Free p) (hz : 0 ≤ z.im) (he : p.eval z ≠ 0) :
    (slope p z).im ≤ 0 := by
  rw [h.sum he]
  exact slope_im _ (fun _ => h.lower) hz

def point (s : ℝ) : ℂ := 1+s*I

theorem point_im (s : ℝ) : (point s).im = s := by simp [point]

theorem Free.drop (h : Free p) (h1 : p.eval 1 = 0) {s : ℝ} (hs : 0 < s) :
    (slope p (point s)).im ≤ -(1/s) := by
  have hh : (1:ℂ) ∈ p.roots := (mem_roots h.ne).mpr h1
  obtain ⟨u,hu⟩ := Multiset.exists_cons_of_mem hh
  have hv : ∀ a ∈ u, a.im ≤ 0 := fun _ ha => h.lower (by rw [hu]; exact Multiset.mem_cons_of_mem ha)
  have hi : 0 < (point s).im := by rwa [point_im]
  rw [h.sum (h _ hi),hu,Multiset.map_cons,Multiset.sum_cons,add_im]
  refine le_trans (add_le_of_nonpos_right (slope_im u hv hi.le)) ?_
  simp [point,one_div,mul_inv_rev]

def spread (k : ℕ) (z w : ℂ) := (1 + ‖w-z‖ / z.im)^k

theorem spread_nonneg (k : ℕ) (w : ℂ) (hz : 0 < z.im) : 0 ≤ spread k z w := by
  unfold spread
  positivity

theorem distance_estimate (hz : 0 < z.im) {a : ℂ} (ha : a.im ≤ 0) (w : ℂ) :
    ‖w-a‖ ≤ (1 + ‖w-z‖ / z.im) * ‖z-a‖ := by
  have he : z.im ≤ ‖z-a‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm (z-a))
    rw [sub_im]
    exact (show z.im ≤ z.im - a.im by linarith).trans (le_abs_self _)
  rw [add_mul,one_mul,add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub w z a).trans (add_le_add_left ?_ _)
  rw [div_mul_eq_mul_div,le_div_iff₀ hz]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

theorem prod_estimate (s : Multiset ℂ) (hs : ∀ a ∈ s, a.im ≤ 0) (hz : 0 < z.im) (w : ℂ) :
    ‖(s.map (w - ·)).prod‖ ≤ spread s.card z w * ‖(s.map (z - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [spread]
  | @cons a s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    simp only [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,norm_mul]
    refine (mul_le_mul (distance_estimate hz hs.1 w) (ih hs.2) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    simp only [spread,pow_succ]
    ring

theorem Free.bound (h : Free p) (hd : p.natDegree ≤ k) (hz : 0 < z.im) (w : ℂ) :
    ‖p.eval w‖ ≤ spread k z w * ‖p.eval z‖ := by
  have hs := IsAlgClosed.splits p
  rw [hs.eval_eq_prod_roots w,hs.eval_eq_prod_roots z,norm_mul,norm_mul,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have he : spread p.roots.card z w ≤ spread k z w := by
    unfold spread
    rw [← hs.natDegree_eq_card_roots]
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hd
  exact (prod_estimate _ (fun _ => h.lower) hz w).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))

end XY.Square.Upper
