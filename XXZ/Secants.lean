module

public import XXZ.MotionLimit

/-!
# Second symmetric differences and the energy and current of a unitary trial
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


open Matrix
variable {r : ℝ}
theorem central_mean (f f' f'' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hd : ∀ x, HasDerivAt f' (f'' x) x) (hr : 0 < r) :
    ∃ u, |u| ≤ r ∧ f r + f (-r) - 2*f 0 = r^2*f'' u := by
  let b := (f r + f (-r) - 2*f 0)/r^2
  let g := fun x => f x - b*x^2/2
  let h := fun x => f' x - b*x
  have hg (x) : HasDerivAt g (h x) x := by
    have he := (hf x).sub ((((hasDerivAt_id' x).pow 2).const_mul b).div_const 2)
    convert he using 1
    unfold h
    ring
  have hh (x) : HasDerivAt h (f'' x - b) x := by
    simpa only [mul_one] using! (hd x).sub ((hasDerivAt_id' x).const_mul b)
  have hc : Continuous g := continuous_iff_continuousAt.mpr (fun x => (hg x).continuousAt)
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope g h hr hc.continuousOn (fun x _ => hg x)
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope g h (neg_neg_of_pos hr) hc.continuousOn
    (fun x _ => hg x)
  have h₁ : h y = h z := by
    rw [he,hz',sub_zero,zero_sub,neg_neg]
    unfold g b
    field_simp
    ring
  obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_slope h (fun x => f'' x - b) (hz.2.trans hy.1)
    (continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt).continuousOn (fun x _ => hh x)
  rw [h₁,sub_self,zero_div,sub_eq_zero] at hu'
  refine ⟨u,abs_le.mpr ⟨(hz.1.trans hu.1).le,(hu.2.trans hy.2).le⟩,?_⟩
  rw [hu']
  unfold b
  field_simp

theorem odd_mean (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hr : 0 < r) :
    ∃ u, |u| ≤ r ∧ f r - f (-r) = 2*r*f' u := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f f' (neg_lt_self hr)
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).continuousOn (fun x _ => hf x)
  exact ⟨u,abs_le.mpr ⟨hu.1.le,hu.2.le⟩,by rw [he,sub_neg_eq_add,← two_mul]; field_simp⟩

theorem energy_diff {f : ℝ → State} {v : State}
    (h : ∀ w, HasDerivAt (fun s => f s w) (v w) r) (t K μ : ℝ) :
    HasDerivAt (fun s => densityEnergy t K μ (f s)) (densityEnergy t K μ v) r := by
  have hr (w) : HasDerivAt (fun s => (f s w).re) (v w).re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (h w)
  simp only [densityEnergy,rho,pairs,joint,corr]
  exact ((((HasDerivAt.fun_sum (fun i _ => hr [(0,true),(step i,false)])).const_mul (-2*t)).sub
    ((hr [(0,true),(0,false)]).const_mul μ)).add
    ((HasDerivAt.fun_sum (fun i _ => hr [(0,true),(0,false),(step i,true),(step i,false)])).const_mul K))

theorem current_diff {f : ℝ → State} {v : State}
    (h : ∀ w, HasDerivAt (fun s => f s w) (v w) r) (t : ℝ) :
    HasDerivAt (fun s => currentMean t (f s)) (currentMean t v) r :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r
    (h [(0,true),(step false,false)])).const_mul (-2*t)

variable {L : ℕ} {T : Generator}

theorem energy_central (hb : (T.box L)ᴴ = -T.box L) (m : Table (Site L)) (t K μ : ℝ)
    (hr : 0 < r) :
    ∃ u, |u| ≤ r ∧ densityEnergy t K μ (motion m T r) + densityEnergy t K μ (motion m T (-r)) -
      2 * densityEnergy t K μ (motion m T 0) = r^2 *
        densityEnergy t K μ (T.action (T.action (motion m T u))) :=
  central_mean _ (fun s => densityEnergy t K μ (T.action (motion m T s))) _
    (fun x => energy_diff (f := motion m T) (v := T.action (motion m T x))
      (fun w => motion_deriv T hb m 0 w x) t K μ)
    (fun x => energy_diff (f := fun s => T.action (motion m T s))
      (v := T.action (T.action (motion m T x))) (fun w => motion_deriv T hb m 1 w x) t K μ) hr

theorem current_central (hb : (T.box L)ᴴ = -T.box L) (m : Table (Site L)) (t : ℝ)
    (hr : 0 < r) :
    ∃ u, |u| ≤ r ∧ currentMean t (motion m T r) - currentMean t (motion m T (-r)) =
      2*r * currentMean t (T.action (motion m T u)) :=
  odd_mean _ _ (fun x => current_diff (f := motion m T) (v := T.action (motion m T x))
    (fun w => motion_deriv T hb m 0 w x) t) hr

end XY.Square.Dynamic
