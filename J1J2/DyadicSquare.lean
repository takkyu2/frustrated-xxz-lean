module

public import J1J2.DyadicShift

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Dyadic

open XY XY.Square XY.Square.Instrument Gram Finset

variable {k : Cell → ℝ} {D : ℝ} {F : Finset Cell} {m n : ℕ} {a : Bool}

variable {A : ℝ} {r : ℕ}

def lower (k : Cell → ℝ) (A : ℝ) (F : Finset Cell) (m : ℕ) :=
  Gram.square k F - 3*A/(2*m)

theorem enlarge (h : Bound k D) (hg : EvenKernel k) (hd : 0 ≤ D) (ha : 0 ≤ A)
    (hr : Rate D A r) (hl : r ≤ m) (hm : 0 < m)
    (hi : Inside F m m) (hc : F.card = m^2) :
    ∃ s : Finset Cell, Inside s (2*m) (2*m) ∧ s.card = (2*m)^2 ∧
      lower k A F m ≤ lower k A s (2*m) := by
  obtain ⟨hx,hi'⟩ := hi.east
  obtain ⟨hy,hi''⟩ := hi'.north
  refine ⟨_,hi'',by rw [double_card,double_card,hc]; ring,?_⟩
  have hp : F.Nonempty := card_pos.mp (by rw [hc]; positivity)
  have hp' : (doubleSet hx).Nonempty := card_pos.mp (by rw [double_card,hc]; positivity)
  have he := duplicate h hg hd ha hr hl hp (n:=m) (by exact hi) (by rw [hc,sq]) hx
  have hs : Span (doubleSet hx) true m (2*m) := fun x =>
    ⟨(hi' x).2.2.1,(hi' x).2.2.2,(hi' x).1,(hi' x).2.1⟩
  have hn := duplicate h hg hd ha hr hl hp' hs (by rw [double_card,hc]; ring) hy
  rw [double_card,hc,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hn
  rw [hc,Nat.cast_pow] at he
  have ht : (m:ℝ) * (A / (m:ℝ)^2) / 2 + m * (A / (2*(m:ℝ)^2)) / 2 +
      3*A/(2*((2*m:ℕ):ℝ)) = 3*A/(2*m) := by
    push_cast
    field_simp
    ring
  unfold lower
  linarith only [he,hn,ht]

theorem large (h : Bound k D) (hg : EvenKernel k) (hd : 0 ≤ D) (ha : 0 ≤ A)
    (hr : Rate D A r) (hl : r ≤ m) (hm : 0 < m)
    (hi : Inside F m m) (hc : F.card = m^2) (N : ℕ) :
    ∃ n : ℕ, r ≤ n ∧ N < n ∧ ∃ s : Finset Cell, Inside s n n ∧ s.card = n^2 ∧
      lower k A F m ≤ lower k A s n := by
  induction N with
  | zero => exact ⟨m,hl,hm,F,hi,hc,le_rfl⟩
  | succ N ih =>
    obtain ⟨n,hl',hn,s,hs,hc',he⟩ := ih
    obtain ⟨u,hu,hh,he'⟩ := enlarge h hg hd ha hr hl' (by omega) hs hc'
    exact ⟨2*n,by omega,by omega,u,hu,hh,he.trans he'⟩

theorem cofinite_estimate {w : ℝ} (hl : Tendsto k cofinite (𝓝 w)) (h : Bound k D) (hg : EvenKernel k) (hd : 0 ≤ D) (ha : 0 ≤ A)
    (hr : Rate D A m) (hm : 0 < m) (hi : Inside F m m) (hc : F.card = m^2) :
    Gram.square k F - w ≤ 3*A/(2*m) := by
  rw [sub_le_comm]
  change lower k A F m ≤ _
  by_contra! he
  obtain ⟨N,hN⟩ := large_window hl he
  obtain ⟨n,_,hn,s,_,hs,hh⟩ := large h hg hd ha hr le_rfl hm hi hc N
  have hl := hN s (by rw [hs]; exact hn.le.trans (Nat.le_self_pow (by decide) n))
  exact hl.not_ge (hh.trans (sub_le_self _ (by positivity)))

theorem estimate (h : Bound k D) (hg : IsKernel k) (hd : 0 ≤ D) (ha : 0 ≤ A)
    (hr : Rate D A m) (hm : 0 < m) (hi : Inside F m m) (hc : F.card = m^2) :
    Gram.square k F - Gram.weight k ≤ 3*A/(2*m) :=
  cofinite_estimate (h.limit hg) h (original hg) hd ha hr hm hi hc

end FrustratedXXZ.Dyadic
