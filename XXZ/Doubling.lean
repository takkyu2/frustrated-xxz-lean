module

public import XXZ.SlideCost

/-!
# A summable dyadic infrared bound in physical space
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Gram
variable {k : Cell → ℝ} {D : ℝ} {F : Finset Cell} {m : ℕ}

def excess (k : Cell → ℝ) (D : ℝ) (F : Finset Cell) (m : ℕ) :=
  Gram.square k F - 3*Real.sqrt D / (2*m)

theorem Bound.enlarge (h : Bound k D) (hg : IsKernel k) (hm : 0 < m)
    (hi : Inside F m m) (hc : F.card = m^2) :
    ∃ s : Finset Cell, Inside s (2*m) (2*m) ∧ s.card = (2*m)^2 ∧
      excess k D F m ≤ excess k D s (2*m) := by
  obtain ⟨hx,hi'⟩ := hi.east
  obtain ⟨hy,hi''⟩ := hi'.north
  refine ⟨_,hi'',by rw [double_card,double_card,hc]; ring,?_⟩
  have hp : F.Nonempty := Finset.card_pos.mp (by rw [hc]; positivity)
  have hp' : (doubleSet hx).Nonempty := Finset.card_pos.mp (by rw [double_card,hc]; positivity)
  have he := h.duplicate hg hp false m hx
  have hn := h.duplicate hg hp' true m hy
  rw [double_card,hc,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hn
  rw [hc,Nat.cast_pow] at he
  have ha : (m:ℝ) * (Real.sqrt D / (m:ℝ)^2) / 2 +
      m * (Real.sqrt D / (2*(m:ℝ)^2)) / 2 + 3 * Real.sqrt D / (2*((2*m:ℕ):ℝ)) =
      3 * Real.sqrt D / (2*m) := by
    push_cast
    field_simp
    ring
  unfold excess
  linarith only [he,hn,ha]

theorem Bound.arbitrary (h : Bound k D) (hg : IsKernel k) (hm : 0 < m)
    (hi : Inside F m m) (hc : F.card = m^2) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ s : Finset Cell, Inside s n n ∧ s.card = n^2 ∧
      excess k D F m ≤ excess k D s n := by
  induction N with
  | zero => exact ⟨m,hm,F,hi,hc,le_rfl⟩
  | succ N ih =>
    obtain ⟨n,hn,s,hs,hc',he⟩ := ih
    obtain ⟨u,hu,hh,he'⟩ := h.enlarge hg (by omega) hs hc'
    exact ⟨2*n,by omega,u,hu,hh,he.trans he'⟩

theorem Bound.square (h : Bound k D) (hg : IsKernel k) (hm : 0 < m)
    (hi : Inside F m m) (hc : F.card = m^2) :
    Gram.square k F - Gram.weight k ≤ 3*Real.sqrt D / (2*m) := by
  rw [sub_le_comm]
  change excess k D F m ≤ _
  by_contra! he
  obtain ⟨N,hN⟩ := large_window (h.limit hg) he
  obtain ⟨n,hn,s,_,hs,hh⟩ := h.arbitrary hg hm hi hc N
  have hl := hN s (by rw [hs]; exact hn.le.trans (Nat.le_self_pow (by decide) n))
  exact hl.not_ge (hh.trans (sub_le_self _ (by positivity)))

theorem Bound.root (h : Bound k D) (hg : IsKernel k) :
    k 0 - 3*Real.sqrt D / 2 ≤ Gram.weight k := by
  have hi : Inside {0} 1 1 := by
    rintro ⟨x,hx⟩
    rw [Finset.mem_singleton] at hx
    subst x
    norm_num
  have hh := h.square hg (by decide) hi (by simp)
  rw [sub_le_comm] at hh
  simpa [Gram.square,cross] using hh

theorem site_inside (L : ℕ) : Inside (XY.Square.square L) (L+3) (L+3) := by
  rintro ⟨x,hx⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  change 0 ≤ ((i.1.val:ℕ):ℤ) ∧ ((i.1.val:ℕ):ℤ) < ((L+3:ℕ):ℤ) ∧
    0 ≤ ((i.2.val:ℕ):ℤ) ∧ ((i.2.val:ℕ):ℤ) < ((L+3:ℕ):ℤ)
  exact ⟨by positivity,by exact_mod_cast i.1.val_lt,by positivity,by exact_mod_cast i.2.val_lt⟩

theorem site_card (L : ℕ) : (XY.Square.square L).card = (L+3)^2 := by
  simp [XY.Square.square,Site,ZMod.card,pow_two]

end XY.Square.Instrument
