module

public import J1J2.Truncate

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {L n : ℕ} {x T r A B C W ε : ℝ} {F : Finset Cell} {f : Cell → ℝ}

/-- Only a charge-weighted upper estimate on the oscillator is needed.
This avoids any isotropy hypothesis on the state. -/
def Budget (f : Cell → ℝ) (A B : ℝ) :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ L, 0 ≤ e L ∧ ∃ m : Site L → ℝ,
    (∀ p s, 4*s*fejer (laplace f) p ≤ m p + e L + s^2*(1-gamma p+e L)) ∧
    ∀ n, (∑ p, m p * Momentum.charge 1 n (gamma p))/volume L ≤
      A*avg L (Momentum.charge 1 n) + B*avg L (Momentum.charge 2 n)

theorem weighted_upper (h : Positive f) (hr : 0 < r) (hn : 0 < n)
    (he : 0 ≤ ε) {m : Site L → ℝ}
    (hm : ∀ p s, 4*s*fejer (laplace f) p ≤ m p + ε + s^2*(1-gamma p+ε))
    (hc : (∑ p, m p * Momentum.charge 1 n (gamma p))/volume L ≤
      A*avg L (Momentum.charge 1 n) + B*avg L (Momentum.charge 2 n)) :
    4*r*transformSum n L f ≤
      (r^2+A+(1+r^2*n)*ε)*avg L (Momentum.charge 1 n) + B*avg L (Momentum.charge 2 n) := by
  have hh (p : Site L) :
      4*r*(symbol n (gamma p)*fejer (laplace f) p) ≤
      (r^2+(1+r^2*n)*ε)*Momentum.charge 1 n (gamma p) + m p*Momentum.charge 1 n (gamma p) := by
    have hu := mode_upper (A:=m p) (B:=0) (gamma_lo p) (gamma_hi p) hn he hr
      (fejer_pos (laplace_positive h) p) (by simpa only [zero_mul,add_zero] using hm p)
    exact hu.trans_eq (by ring)
  have hu := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun p _ => hh p) (volume_pos L).le
  rw [← mul_sum,sum_add_distrib,← mul_sum,add_div] at hu
  unfold transformSum avg
  unfold avg at hc
  simp only [div_eq_mul_inv] at hu hc ⊢
  linarith only [hu,hc]

theorem Budget.truncated (h : Budget f A B) (hg : Gram.IsKernel f)
    (hf : ∀ x, |f x| ≤ 1) (hr : 0 < r) (hn : 0 < n) :
    4*r*(near f - walk f (n+1) 0) ≤ (r^2+A)*Momentum.fee 1 n + B*Momentum.fee 2 n := by
  obtain ⟨e,hl,he⟩ := h
  have ha := (hl.const_mul (1+r^2*n)).const_add (r^2+A)
  rw [mul_zero,add_zero] at ha
  have hu := (ha.mul (sum_limit (j:=1) (by decide) n)).add
    ((sum_limit (j:=2) (by decide) n).const_mul B)
  refine le_of_tendsto_of_tendsto
    ((transform_limit (kernel_even hg) hf n).const_mul (4*r)) hu (Eventually.of_forall fun L => ?_)
  obtain ⟨hp,m,hm,hc⟩ := he L
  exact weighted_upper (kernel_positive hg) hr hn hp hm (hc n)

theorem Budget.order (h : Budget f A B) (hg : Gram.IsKernel f) (hf : ∀ x, |f x| ≤ 1)
    (hr : 0 < r) {a b : ℝ} (ha : A ≤ a) (hb : B ≤ b) (ha' : 0 ≤ a) (hb' : 0 ≤ b) :
    near f - ((r^2+a)*0.489 + b*0.373)/(4*r) ≤ Gram.weight f := by
  apply Gram.weight_bound
  intro F hF
  obtain ⟨C,hc,hw⟩ := window_control hF
  have hh (n : ℕ) (hn : 0 < n) (hp : Even n) :
      4*r*(near f - Gram.square f F - C/((n:ℝ)+1)*f 0) ≤ (r^2+a)*0.489 + b*0.373 := by
    refine le_trans ?_ ((h.truncated hg hf hr hn).trans (add_le_add
      (mul_le_mul (by linarith only [ha] : r^2+A ≤ r^2+a) (fees n).1 (fee_nonneg ..) (by positivity))
      (mul_le_mul hb (fees n).2 (fee_nonneg ..) hb')))
    have hu := window_lower (kernel_even hg) hf (kernel_positive hg) hp F hc hw
    exact mul_le_mul_of_nonneg_left (by linarith only [hu]) (by positivity)
  have hd : Tendsto (fun n : ℕ => C/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  have hn : Tendsto (fun n : ℕ => 2*(n+1)) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by simp only [id]; omega) tendsto_id
  have he := le_of_tendsto ((tendsto_const_nhds (x:=near f - Gram.square f F) |>.sub
    ((hd.comp hn).mul_const (f 0))).const_mul (4*r)) (Eventually.of_forall fun n =>
      hh (2*(n+1)) (by omega) ⟨n+1,by omega⟩)
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  linarith

end FrustratedXXZ
