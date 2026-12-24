module

public import XXZ.RebatePi

/-!
# A criterion for the Bragg atom using an explicit local commutator bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

def Bill (t K : ℝ) (q : Bool) (D : ℝ) :=
  ∀ {L : ℕ} {ψ : Wave (Site L)}, Ground t K (2*K) L ψ →
    ∀ i, second (axis q i) (liftCost t K ψ) ψ ≤ D

theorem Selected.paid (h : Selected t K ω) (ht : 0 < t) (hk : 0 ≤ K)
    (hj : 0 < Instrument.weight q t K) (hb : Bill t K q D) (r : ℝ) :
    Saved (kernel q ω) (offset q t K ω / Instrument.weight q t K)
      (slope q t K ω / Instrument.weight q t K)
      (4*r*(offset q t K ω*coeff₁ - slope q t K ω*coeff₂) - r^2*D) := by
  obtain ⟨l,φ,hl,hw,hg⟩ := h.realizes
  have ha := (offset_cont q t K).continuousAt.tendsto.comp hw
  have hc := (slope_cont q t K).continuousAt.tendsto.comp hw
  refine ⟨l,_,_,_,_,fun i => structureFactor q (φ i),hl,
    (kernel_cont q).continuousAt.tendsto.comp hw,
    ha.div_const _,hc.div_const _,
    (((ha.mul (weight₁_limit.comp hl)).sub (hc.mul (weight₂_limit.comp hl))).const_mul _).sub_const _,?_⟩
  intro i
  obtain ⟨he,hv,m,hm⟩ := hg i
  exact ⟨result he ht hk hv hm q hj, lower_dark he ht hv hm q r (hb hv)⟩

def gain (A B D s : ℝ) := 4*s*(A*coeff₁-B*coeff₂) - s^2*D

theorem Selected.special (h : Selected t K ω) (ht : 0 < t) (hk : 0 ≤ K)
    (hj : 0 < Instrument.weight q t K)
    (hb : Bill t K q D) (hD : D ≤ (Instrument.weight q t K)^2*C)
    (s : ℝ) (hr : 0 < r)
    (ha : offset q t K ω / Instrument.weight q t K ≤ a)
    (hc : slope q t K ω / Instrument.weight q t K ≤ b) (ha' : 0 ≤ a) (hb' : 0 ≤ b) :
    near (kernel q ω) +
      gain (offset q t K ω / Instrument.weight q t K)
        (slope q t K ω / Instrument.weight q t K) C s -
      ((r^2+a)*0.489 + b*0.373)/(4*r) ≤ Gram.weight (kernel q ω) := by
  apply le_trans _ ((h.paid ht hk hj hb (s/Instrument.weight q t K)).infrared hr ha hc ha' hb')
  gcongr
  unfold gain
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hD (sq_nonneg s)]

end XY.Square.Momentum
