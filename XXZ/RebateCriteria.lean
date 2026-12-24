module

public import XXZ.RebateSum
public import XXZ.RebateRoot

/-!
# Two explicit local bounds on the negative-cosine part of the momentum integral
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

theorem spin_bill (ht : 0 < t) (hk : 0 ≤ K) (q : Bool) : Bill t K q (spinPrice q t K ^ 2) := by
  intro L ψ hg i
  let a := spinPrice q t K ^ 2
  have he (b) : mass (along q t K i b *ᵥ ψ) ≤ a / 4 := by
    rw [along,Matrix.add_mulVec]
    apply (Selection.mass_add_le ..).trans
    have hl (j : Site L) : mass (force q t K i j *ᵥ ψ) ≤ a/16 := force_bound ht hk hg.1 q i _
    linarith only [hl (i + project L (step b)),hl (i - project L (step b))]
  rw [second_local hg,Matrix.add_mulVec]
  apply (Selection.mass_add_le ..).trans
  change _ ≤ a
  linarith only [he true,he false]

theorem Selected.axis_gain (h : Selected t K ω) (ht : 0 < t) (hk : 0 < K) (hr : 0 < r)
    (ha : 4*t*Cx ω/K ≤ x) (hx : 0 ≤ x) (s : ℝ) (hu : (4*t)^2 ≤ K^2*C) :
    Cz ω + gain (4*t*Cx ω/K) (4*t*Cx ω/K) C s -
      ((r^2+x)*0.489+x*0.373)/(4*r) ≤ bz ω := by
  have he : near (kernel true ω) = Cz ω := by
    simp only [near,kernel,ite_true,(h.edges ht _).2,add_self_div_two]
  rw [← checker_weight (h.min ht).1,← he]
  exact h.special (q := true) ht hk.le hk (spin_bill ht hk.le true) hu s hr ha ha hx hx

theorem Selected.plane_gain (h : Selected t K ω) (ht : 0 < t) (hk : 0 ≤ K) (hr : 0 < r)
    (ha : (2*t*Cx ω + K*Cz ω)/(2*t) ≤ x) (hb : (K*Cx ω + 2*t*Cz ω)/(2*t) ≤ z)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (s : ℝ) (hu : (2*t+K)^2 ≤ (2*t)^2*C) :
    Cx ω + gain ((2*t*Cx ω + K*Cz ω)/(2*t)) ((K*Cx ω + 2*t*Cz ω)/(2*t)) C s -
      ((r^2+x)*0.489+z*0.373)/(4*r) ≤ condensate ω / 2 := by
  have hw := h.min ht
  have hh := half_rho ht hk hw
  have he : near (kernel false ω) = Cx ω := by
    simp only [near,kernel,Bool.false_eq_true,ite_false,transverse_eq_half hw.1 h.symm hh,
      oneBody,(h.edges ht _).1]
    ring
  rw [← x_weight hw.1 h.symm hh]
  nth_rw 1 [← he]
  exact h.special (q := false) ht hk (show 0 < 2*t by positivity) (spin_bill ht hk false) hu s hr ha hb hx hz

end XY.Square.Momentum
