module

public import XXZ.TwoLine

/-!
# Factorization when the mixed logarithmic derivative vanishes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Complex Polynomial

variable {F : ℂ → ℂ → ℂ} {k n : ℕ} {z : ℂ}

theorem Deg.eq_upper {f g : ℂ → ℂ} (hf : Deg n f) (hg : Deg n g)
    (h : ∀ w : ℂ, 0 < w.im → f w = g w) : f = g := by
  obtain ⟨p,hp,pe⟩ := hf.sub hg
  have he (w : ℂ) : jet p w ≤ 0 := by
    have hh := grid hp I w (fun _ => 0) (le_refl (0:ℝ)) (fun i => by
      simp [pe,h _ (show 0 < (node I i).im by simp [node])])
    rwa [mul_zero] at hh
  ext w : 1
  apply sub_eq_zero.mp
  rw [← show p.eval w = f w - g w from pe w]
  exact norm_le_zero_iff.mp ((le_add_of_nonneg_right (norm_nonneg _)).trans (he w))

theorem Pair.zero_wr (h : Pair k n F) (hc : Pair.cross F 0 = 0) (hz : 0 < z.im)
    {p q d} (r : Pair.Frame F k z p q d) : wr q p = 0 := by
  have he (w : ℂ) : jet (wr q p * p) w ≤ 0 := by
    have hh := grid (p := wr q p * p)
      (natDegree_mul_le.trans (Nat.add_le_add (wr_degree r.qk r.pk) r.pk))
      0 w (Pair.stepCost k z) (le_refl (0:ℝ)) (fun i => by
        simpa [node,hc] using h.wr_control r hz (i:ℝ))
    rwa [mul_zero] at hh
  have hv : wr q p * p = 0 := by
    apply Polynomial.funext
    intro w
    rw [eval_zero]
    exact norm_le_zero_iff.mp ((le_add_of_nonneg_right (norm_nonneg _)).trans (he w))
  exact (mul_eq_zero.mp hv).resolve_right r.pf.ne

theorem Pair.independent (h : Pair k n F) (hc : Pair.cross F 0 = 0) (x y : ℂ) :
    F x y = F x 0 * F 0 y := by
  suffices ∀ z : ℂ, 0 < z.im → ∀ v, F v z = F v 0 * F 0 z by
    exact congrFun ((h.right x).eq_upper ((h.right 0).const_mul (F x 0))
      (fun w hw => this w hw x)) y
  intro z hz
  obtain ⟨p,q,d,r⟩ := h.frame hz
  have he := h.zero_wr hc hz r
  let S := {v : ℂ | 0 < v.im}
  let f := fun v => q.eval v / p.eval v
  have hd (v : ℂ) (hv : v ∈ S) : HasDerivAt f 0 v := by
    have hh := (q.hasDerivAt v).div (p.hasDerivAt v) (r.pf v hv)
    have hy := congrArg (eval v) he
    rw [wr,eval_sub,eval_mul,eval_mul,eval_zero] at hy
    rw [hy,zero_div] at hh
    exact hh
  have ho : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hs : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    change 0 < u.im at hu
    change 0 < v.im at hv
    change 0 < (a • u + b • v).im
    rw [Complex.add_im,Complex.smul_im,Complex.smul_im,smul_eq_mul,smul_eq_mul]
    rcases ha.eq_or_lt with h₁|h₁
    · subst a; simp_all [S]
    exact add_pos_of_pos_of_nonneg (mul_pos h₁ hu) (mul_nonneg hb hv.le)
  have hf : (fun w => F w z) = fun w => F w 0 * f I := by
    apply (h.left z).eq_upper ((h.left 0).mul_const (f I))
    intro w hw
    have hv := ho.is_const_of_deriv_eq_zero hs.isPreconnected
      (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (hd v hv).deriv) (show w ∈ S from hw) (show I ∈ S by simp [S])
    rw [← hv,← r.qe,← r.pe]
    exact (mul_div_cancel₀ _ (r.pf w hw)).symm
  have hj := congrFun hf 0
  simp only [h.origin,one_mul] at hj
  intro v
  rw [hj]
  exact congrFun hf v

end XY.Square.Upper
