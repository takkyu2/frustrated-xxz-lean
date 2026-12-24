module

public import XXZ.Rayleigh

/-!
# A uniform two-line comparison with no dependence on the second degree
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper

open Complex Polynomial

namespace Pair

variable {F : ℂ → ℂ → ℂ} {k n : ℕ} {z : ℂ} {p q d : ℂ[X]}

structure Frame (F : ℂ → ℂ → ℂ) (k : ℕ) (z : ℂ) (p q d : ℂ[X]) : Prop where
  pf : Free p
  qf : Free q
  pk : p.natDegree ≤ k
  qk : q.natDegree ≤ k
  dk : d.natDegree ≤ k
  pe : ∀ x, p.eval x = F x 0
  qe : ∀ x, q.eval x = F x z
  de : ∀ x, d.eval x = residual F x

theorem frame (h : Pair k n F) (hz : 0 < z.im) :
    ∃ p q d, Frame F k z p q d := by
  obtain ⟨p,hp,he⟩ := h.left 0
  obtain ⟨q,hq,hf⟩ := h.left z
  obtain ⟨d,hd,hg⟩ := (h.deg_y 0).sub ((h.left 0).const_mul (dy F 0 0))
  exact ⟨p,q,d,fun x hx => (he _).trans_ne (h.nz_left hx),
    fun x hx => (hf _).trans_ne (h.regular x z hx hz),hp,hq,hd,he,hf,hg⟩

theorem Frame.slope_p (r : Frame F k z p q d) (x) :
    slope p x = dx F x 0 / F x 0 := by
  rw [slope,r.pe,← (p.hasDerivAt x).deriv,funext r.pe]
  rfl

theorem Frame.slope_q (r : Frame F k z p q d) (x) :
    slope q x = dx F x z / F x z := by
  rw [slope,r.qe,← (q.hasDerivAt x).deriv,funext r.qe]
  rfl

theorem frame_wr (h : Pair k n F) (r : Frame F k z p q d) (x : ℂ) :
    (wr d p).eval x = cross F x := by
  have hh := ((h.deg_y 0).diff x).hasDerivAt.sub
    (((h.left 0).diff x).hasDerivAt.const_mul (dy F 0 0))
  have he : (derivative d).eval x = dx (dy F) x 0 - dy F 0 0 * dx F x 0 := by
    rw [← (d.hasDerivAt x).deriv,funext r.de]
    exact hh.deriv
  have hf : (derivative p).eval x = dx F x 0 := by
    rw [← (p.hasDerivAt x).deriv,funext r.pe]
    rfl
  rw [wr,eval_sub,eval_mul,eval_mul,he,hf,r.pe,r.de,residual,cross]
  ring

theorem residual_jet (h : Pair k n F) (r : Frame F k z p q d) (hz : 0 < z.im) (w : ℂ) :
    jet d w ≤ size k z w * (‖cross F 0‖ * ‖p.eval z‖) := by
  refine grid r.dk I w _ (by positivity) fun i => ?_
  have hi : (node I i).im = 1 := by simp [node]
  have hu := h.residual_bound (show 0 < (node I i).im by rw [hi]; norm_num)
  rw [← r.de,← r.pe,hi,div_one] at hu
  refine hu.trans ?_
  have hd := r.pf.bound r.pk hz (node I i)
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
  have hs := spread_nonneg k (node I i) hz
  let a := ‖node I i‖^2
  change a * _ * _ ≤ (1+a) * _ * _
  nlinarith only [mul_nonneg hs (mul_nonneg (norm_nonneg (cross F 0)) (norm_nonneg (p.eval z)))]

theorem propagate (h : Pair k n F) (r : Frame F k z p q d) (hz : 0 < z.im) (a : ℝ) :
    ‖((wr q p)*p).eval (a:ℂ)‖ ≤ (‖z‖^2 / z.im) * ‖(wr d p).eval (a:ℂ)‖ * ‖q.eval (a:ℂ)‖ := by
  by_cases ha : F a 0 = 0
  · rw [eval_mul,r.pe,ha,mul_zero,norm_zero]
    positivity
  have hp := (r.pe _).trans_ne ha
  have hq := (r.qe _).trans_ne (h.along a ha hz)
  rw [eval_mul,wr_eval hq hp,r.slope_p,r.slope_q,norm_mul,norm_mul,norm_mul,
    h.frame_wr r,r.pe]
  have hu := h.variation a ha hz
  rw [norm_div,norm_pow] at hu
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (norm_nonneg (q.eval (a:ℂ)))) (norm_nonneg (F a 0)))
      (norm_nonneg (F a 0))).trans_eq ?_
  have hh := norm_ne_zero_iff.mpr ha
  field_simp

def stepCost (k : ℕ) (z w : ℂ) :=
  ‖z‖^2 / z.im * size k z w ^ 2 * spread k z w

def cost (k : ℕ) (z : ℂ) := weigh (k+k+k) 0 z (stepCost k z)

theorem cost_pos (k : ℕ) (z : ℂ) : 0 < cost k z := weigh_pos ..

theorem wr_control (h : Pair k n F) (r : Frame F k z p q d) (hz : 0 < z.im) (a : ℝ) :
    ‖((wr q p)*p).eval (a:ℂ)‖ ≤ stepCost k z a *
       (‖cross F 0‖ * ‖p.eval z‖^2 * ‖q.eval z‖) := by
  have h₁ := (wr_bound d p a).trans (mul_le_mul (h.residual_jet r hz a)
    (r.pf.jet_bound r.pk hz a) (by unfold jet; positivity)
    (mul_nonneg (size_pos ..).le (by positivity)))
  have hv := r.qf.bound r.qk hz a
  refine (h.propagate r hz a).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left h₁ (by positivity)) hv (norm_nonneg _)
      (mul_nonneg (by positivity) (mul_nonneg (by have := size_pos k z a; positivity)
        (by have := size_pos k z a; positivity)))).trans_eq ?_)
  unfold stepCost
  ring

theorem comparison (h : Pair k n F) (hz : 0 < z.im) :
    ‖dx F z z / F z z - dx F z 0 / F z 0‖ ≤ cost k z * ‖cross F 0‖ := by
  obtain ⟨p,q,d,r⟩ := h.frame hz
  have he := grid (p := wr q p * p)
    (natDegree_mul_le.trans (Nat.add_le_add (wr_degree r.qk r.pk) r.pk))
    0 z (stepCost k z) (r := ‖cross F 0‖ * ‖p.eval z‖^2 * ‖q.eval z‖)
    (by positivity) (fun i => by simpa [node] using h.wr_control r hz (i:ℝ))
  have hp := r.pf z hz
  have hq := r.qf z hz
  have hh := (le_add_of_nonneg_right (norm_nonneg _)).trans he
  rw [eval_mul,wr_eval hq hp,norm_mul,norm_mul,norm_mul,r.slope_p,r.slope_q] at hh
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos (norm_pos_iff.mpr hp) 2) (norm_pos_iff.mpr hq))
  unfold cost
  linarith only [hh]

end Pair

end XY.Square.Upper
