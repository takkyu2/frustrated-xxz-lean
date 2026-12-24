module

public import XXZ.UpRoots

/-!
# Logarithmic growth on a vertical ray and the cost of roots near its endpoint
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper

open Complex Polynomial

def dist2 (a b s : ℝ) := a^2 + (s+b)^2
def weight (a b s : ℝ) := s * (s+b) / dist2 a b s

variable {b s t : ℝ}

theorem dist2_pos (a : ℝ) (hb : 0 ≤ b) (hs : 0 < s) : 0 < dist2 a b s := by
  unfold dist2
  positivity

theorem weight_mono (a : ℝ) (hb : 0 ≤ b) (hs : 0 < s) (ht : s ≤ t) :
    weight a b s ≤ weight a b t := by
  have hp := hs.trans_le ht
  rw [weight,weight,div_le_div_iff₀ (dist2_pos _ hb hs) (dist2_pos _ hb hp)]
  unfold dist2
  have hx : s * (s+b) ≤ t * (t+b) :=
    mul_le_mul ht (by linarith) (by positivity) hp.le
  have hy : s * (t+b) ≤ t * (s+b) := by linarith only [mul_le_mul_of_nonneg_right ht hb]
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg a),
    mul_le_mul_of_nonneg_right hy (show 0 ≤ (s+b)*(t+b) by positivity)]

theorem log_growth (a : ℝ) (hb : 0 ≤ b) (hs : 0 < s) (hu : s ≤ 1) :
    Real.log (dist2 a b s) ≤ 2 * weight a b s * Real.log s + Real.log (dist2 a b 1) := by
  let C := 2 * weight a b s
  let f := fun t => Real.log (dist2 a b t) - C * Real.log t
  let g := fun t => (2*(t+b)) / dist2 a b t - C / t
  have hd (t) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have he : HasDerivAt (dist2 a b) (2*(t+b)) t := by
      unfold dist2
      simpa using ((((hasDerivAt_id' t).add_const b).pow 2).const_add (a^2))
    dsimp only [f,g]
    simpa only [div_eq_mul_inv] using!
      (he.log (dist2_pos a hb ht).ne').sub ((Real.hasDerivAt_log ht.ne').const_mul C)
  have hm : MonotoneOn f (Set.Ici s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici _)
      (fun t ht => (hd t (hs.trans_le ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (hs.trans_le (interior_subset ht))).hasDerivWithinAt) ?_
    intro t ht
    have hst : s ≤ t := interior_subset ht
    have htp := hs.trans_le hst
    have he := weight_mono a hb hs hst
    rw [show g t = 2 * (weight a b t - weight a b s) / t by
      dsimp [g,C,weight]
      have hu' := (dist2_pos a hb hs).ne'
      have hv' := (dist2_pos a hb htp).ne'
      field_simp]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr he)) htp.le
  have he := hm (show s ∈ Set.Ici s from le_rfl) hu hu
  simp only [f,C,Real.log_one,mul_zero,sub_zero] at he
  linarith only [he]

theorem norm_distance (a : ℂ) (s : ℝ) :
    ‖point s - a‖^2 = dist2 (1-a.re) (-a.im) s := by
  rw [Complex.sq_norm]
  simp [point,normSq_apply,dist2,sub_eq_add_neg,pow_two]

theorem root_growth {a : ℂ} (ha : a.im ≤ 0) (hs : 0 < s) (hu : s ≤ 1) :
    ‖1-a‖ ≤ Real.exp (Real.log s * (-s * (1/(point s-a)).im)) * ‖point 1-a‖ := by
  have he : -s * (1/(point s-a)).im = weight (1-a.re) (-a.im) s := by
    rw [one_div,inv_im,sub_im,point_im,Complex.normSq_eq_norm_sq,norm_distance]
    unfold weight
    ring
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_distance]
  have h1 := dist2_pos (1-a.re) (neg_nonneg.mpr ha) (by norm_num : (0:ℝ)<1)
  have h2 := dist2_pos (1-a.re) (neg_nonneg.mpr ha) hs
  calc
    _ ≤ dist2 (1-a.re) (-a.im) s := by
      rw [Complex.sq_norm,normSq_apply,sub_re,sub_im,one_im,one_re]
      unfold dist2
      nlinarith
    _ ≤ _ := by
      have hh := Real.exp_le_exp.mpr (log_growth (1-a.re) (neg_nonneg.mpr ha) hs hu)
      rw [Real.exp_log h2,Real.exp_add,Real.exp_log h1,show
        2 * weight (1-a.re) (-a.im) s * Real.log s =
        2 * (Real.log s * weight (1-a.re) (-a.im) s) by ring,two_mul,Real.exp_add] at hh
      simpa only [pow_two] using hh

theorem roots_growth (u : Multiset ℂ) (ha : ∀ a ∈ u, a.im ≤ 0)
    (hs : 0 < s) (hu : s ≤ 1) :
    ‖(u.map (1 - ·)).prod‖ ≤
      Real.exp (Real.log s * (-s * ((u.map (fun a => 1/(point s-a))).sum).im)) *
      ‖(u.map (point 1 - ·)).prod‖ := by
  induction u using Multiset.induction_on with
  | empty => simp
  | @cons a u ih =>
    simp only [Multiset.forall_mem_cons] at ha
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,norm_mul,add_im,
      mul_add,Real.exp_add]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (root_growth ha.1 hs hu) (ih ha.2) (norm_nonneg _) (by positivity)

theorem Free.growth {p : ℂ[X]} (h : Free p) (hs : 0 < s) (hu : s ≤ 1) :
    ‖p.eval 1‖ ≤ Real.exp (Real.log s * (-s * (slope p (point s)).im)) * ‖p.eval (point 1)‖ := by
  have he := IsAlgClosed.splits p
  rw [h.sum (h _ (by rwa [point_im])),he.eval_eq_prod_roots,he.eval_eq_prod_roots (point 1),
    norm_mul,norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (roots_growth _ (fun _ => h.lower) hs hu) (norm_nonneg _)

end XY.Square.Upper
