module

public import J1J2.FourierForm

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {X : Type} [Fintype X] {L : ℕ} {f : Cell → ℝ}
  {x : Cell} {p : Site L} {A B : ℝ}

theorem cos_mul (p x y : Site L) :
    (tone p x).re * (tone p y).re =
      ((tone p (x-y)).re + (tone p (x+y)).re)/2 := by
  rw [tone_sub,tone_add,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem ortho_row (i x : Site L) (u : Site L → ℝ) :
    ∑ p, (tone p x).re * (∑ j, (tone p (j-i)).re * u j) =
      volume L * (u (i+x) + u (i-x))/2 := by
  simp only [mul_sum,← mul_assoc,cos_mul]
  rw [sum_comm]
  have h1 (j : Site L) : x - (j-i) = 0 ↔ j = i+x := by
    rw [sub_eq_zero,eq_comm,sub_eq_iff_eq_add',add_comm]
  have h2 (j : Site L) : x + (j-i) = 0 ↔ j = i-x := by
    rw [add_comm,sub_add_eq_add_sub,sub_eq_zero,eq_sub_iff_add_eq]
  have hr (u : Site L) : ∑ p, (tone p u).re = if u = 0 then volume L else 0 := by
    simp_rw [fun p => tone_symm p u]
    rw [← Complex.re_sum,sum_tone]
    split <;> simp
  simp only [← sum_mul,← sum_div,sum_add_distrib,hr,h1,h2]
  simp only [add_div,ite_div,zero_div,add_mul,ite_mul,zero_mul,sum_add_distrib]
  simp
  ring

def localAverage (L : ℕ) (f : Cell → ℝ) (x : Cell) :=
  block L (fun i => f (liftSite L (i+project L x)-liftSite L i))

theorem fejer_words (he : ∀ x, f (-x) = f x) (L : ℕ) (x : Cell) :
    ∑ p : Site L, (tone p (project L x)).re * fejer f p = volume L * localAverage L f x := by
  let d := project L x
  let F (i j : Site L) := f (liftSite L j-liftSite L i)
  have hs : ∑ i, F i (i-d) = ∑ i, F i (i+d) := by
    rw [← Equiv.sum_comp (Equiv.addRight d) (fun i => F i (i-d))]
    apply sum_congr rfl
    intro i _
    rw [Equiv.coe_addRight,add_sub_cancel_right]
    unfold F
    rw [← he,neg_sub]
  change (∑ p, (tone p d).re *
    ((∑ i, ∑ j, (tone p (j-i)).re * F i j)/volume L)) =
    volume L * block L (fun i => F i (i+d))
  simp only [← mul_div_assoc,← sum_div,block_formula]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  have ho i := ortho_row i d (F i)
  simp only [mul_sum] at ho
  simp only [ho]
  simp only [← sum_div,← mul_sum,sum_add_distrib,hs]
  ring

theorem localAverage_limit {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    Tendsto (fun L => localAverage L f) atTop (𝓝 f) := by
  apply tendsto_pi_nhds.mpr
  intro x
  have hz := (seamCost_limit x).const_mul C
  rw [mul_zero] at hz
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) hz
  let u (i : Site L) := f (liftSite L (i+project L x)-liftSite L i)
  have ha : localAverage L f x - f x = block L (fun i => u i - f x) := by
    change block L u - _ = _
    conv_lhs => rhs; rw [← block_const L (f x)]
    simp only [block,smul_sub,sum_sub_distrib]
  rw [Real.norm_eq_abs,ha,block_mul]
  refine le_trans ?_ (block_le L (f:=fun i => |u i-f x|) ?_)
  · simp only [block,smul_eq_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_pos (inv_pos.mpr (volume_pos _))])
  intro i
  by_cases he : liftSite L (i+project L x) = liftSite L i + x
  · simp [u,seamCost,he]
  rw [seamCost,ite_eq_right he]
  exact (abs_sub _ _).trans (by linarith only [show |u i| ≤ C from h _,h x])

end FrustratedXXZ
