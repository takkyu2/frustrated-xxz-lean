module

public import XXZ.Infrared

/-!
# Taking both quadratures of the horizontal gradient in a general ensemble
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


variable {L : ℕ} {m : Table (Site L)} {t K : ℝ}

def next (x : Site L) := x + project L (step false)
def grad (m : Table (Site L)) (x : Site L) := m [(x,false)] - m [(next x,false)]
def xFee (t : ℝ) (m : Table (Site L)) := ∑ x, t*(grad m x).re^2

theorem xFee_mix (ht : 0 ≤ t) (m n : Table (Site L)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    xFee t (a • m + b • n) ≤ a*xFee t m + b*xFee t n := by
  rw [xFee,xFee,xFee,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have he : (grad (a • m + b • n) x).re = a*(grad m x).re + b*(grad n x).re := by
    simp only [grad,Pi.add_apply,Pi.smul_apply,Complex.sub_re,Complex.add_re,Complex.smul_re,
      smul_eq_mul]
    ring
  rw [he]
  have hh := mul_nonneg (mul_nonneg (mul_nonneg ht ha) hb)
    (sq_nonneg ((grad m x).re - (grad n x).re))
  linear_combination hh + (a*t*(grad m x).re^2 + b*t*(grad n x).re^2)*hab

theorem read_px (ψ : Wave (Site L)) (x : Site L) :
    (pureMoments ψ [(x,false)]).re = Mirror.px ψ x := by
  have he := ev_adjoint ψ (ladder x true)
  rw [ladder_adj,Bool.not_true] at he
  simp [Mirror.px,pureMoments,he]

theorem xFee_le (ht : 0 ≤ t) (hk : 0 ≤ K) (hL : Even (L+3))
    (hm : m ∈ ensembles (Site L)) :
    -boxPressure t K (2*K) L * volume L + xFee t m ≤ total t K (2*K) L m := by
  refine ensemble_induction hm (fun n => -boxPressure t K (2*K) L * volume L + xFee t n ≤
    total t K (2*K) L n) (isClosed_le ?_ ?_) ?_ ?_
  · unfold xFee grad; fun_prop
  · unfold total XY.total pair countPairs joint; fun_prop
  · intro x hx y hy a b ha hb hab
    rw [total_convex]
    linarith only [xFee_mix ht x y ha hb hab,mul_le_mul_of_nonneg_left hx ha,
      mul_le_mul_of_nonneg_left hy hb,congrArg (· * (-boxPressure t K (2*K) L * volume L)) hab]
  intro ψ hψ
  rw [total_pure]
  refine le_trans ?_ (Mirror.gaussian ht hk hL hψ)
  apply add_le_add le_rfl
  simp only [xFee,grad,Complex.sub_re,read_px,Mirror.total,Fintype.sum_bool,next]
  apply le_add_of_nonneg_of_le (Finset.sum_nonneg fun x _ => by unfold Mirror.fee; positivity)
  exact Finset.sum_le_sum fun x _ => le_add_of_nonneg_right (by positivity)

theorem rotated_pair {X : Type} (m : Table X) (f : X → ℂ) (x y : X) :
    pair (rotate f m) x y = (conj (f x)*f y*m [(x,true),(y,false)]).re := by
  simp [pair,rotate,wordPhase]

theorem rotated_joint {X : Type} (m : Table X) {f : X → ℂ} (hf : ∀ x, ‖f x‖ = 1) (x y : X) :
    joint (rotate f m) x y = joint m x y := by
  have he (x) : conj (f x) * f x = 1 := by rw [mul_comm,unit_mul_conj (hf x)]
  simp [joint,rotate,wordPhase,he]

theorem flat_phase (t K μ : ℝ) (m : Table (Site L)) :
    total t K μ L (rotate (fun _ => Complex.I) m) = total t K μ L m := by
  simp only [total,countPairs,XY.total,rotated_pair,rotated_joint m (fun _ => Complex.norm_I)]
  simp [pair]

theorem grad_bound (ht : 0 ≤ t) (hk : 0 ≤ K) (hL : Even (L+3))
    (hm : m ∈ ensembles (Site L)) :
    -boxPressure t K (2*K) L * volume L + (∑ x, t/2*‖grad m x‖^2) ≤ total t K (2*K) L m := by
  have hh := xFee_le ht hk hL (ensemble_rotate (q:=fun _ => Complex.I) (fun _ => Complex.norm_I) hm)
  rw [flat_phase] at hh
  have he : ∑ x, t/2*‖grad m x‖^2 =
      (xFee t m + xFee t (rotate (fun _ => Complex.I) m))/2 := by
    rw [xFee,xFee,← Finset.sum_add_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hv : grad (rotate (fun _ => Complex.I) m) x = Complex.I * grad m x := by
      simp [grad,rotate,wordPhase,mul_sub]
    rw [hv,Complex.sq_norm,Complex.normSq_apply,Complex.I_mul_re]
    ring
  rw [he]
  linarith only [xFee_le ht hk hL hm,hh]

end XY.Square.Dynamic
