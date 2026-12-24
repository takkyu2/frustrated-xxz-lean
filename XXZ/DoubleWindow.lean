module

public import XXZ.Flat

/-!
# Exact addition of two disjoint translates of a window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Gram

variable {k : Cell → ℝ} {D : ℝ} {F : Finset Cell} {z : Cell}

def shifted (k : Cell → ℝ) (F : Finset Cell) (z : Cell) :=
  cross k (inPatch F) (translated z F) / (F.card:ℝ)^2

theorem shifted_zero (k : Cell → ℝ) (F : Finset Cell) : shifted k F 0 = Gram.square k F := by
  simp [shifted,Gram.square,translated,inPatch,cross]

theorem shifted_le (h : IsKernel k) (F : Finset Cell) (z : Cell) :
    shifted k F z ≤ Gram.square k F := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hh : cross k (translated z F) (translated z F) = cross k (inPatch F) (inPatch F) := by
    simp [cross,translated]
  have hc := h.compare (inPatch F) (translated z F) 1 1
  rw [hh] at hc
  change _ ≤ cross k (inPatch F) (inPatch F)
  linarith

theorem cross_flip (h : IsKernel k) {X Y : Type} [Fintype X] [Fintype Y]
    (u : X ↪ Cell) (v : Y ↪ Cell) : cross k v u = cross k u v := by
  obtain ⟨s,i,j,hi,hj⟩ := pick_union u v
  obtain ⟨m,A,hm,he⟩ := h s
  have hh := hm.adj ((∑ x, A (i x))ᴴ * ∑ y, A (j y))
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at hh
  have hr := congrArg Complex.re hh
  rw [Complex.conj_re,Gram.expand he,Gram.expand he,hi,hj] at hr
  exact hr

def Apart (F : Finset Cell) (z : Cell) := ∀ i j : F, i.val ≠ z + j.val

def twoCopies (h : Apart F z) : (F ⊕ F) ↪ Cell where
  toFun := Sum.elim (inPatch F) (translated z F)
  inj' := by
    intro a b he
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl ((inPatch F).injective he)
      | inr j => exact (h i j he).elim
    | inr i =>
      cases b with
      | inl j => exact (h j i he.symm).elim
      | inr j => exact congrArg Sum.inr ((translated z F).injective he)

def doubleSet (h : Apart F z) := Finset.univ.map (twoCopies h)

theorem double_card (h : Apart F z) : (doubleSet h).card = 2*F.card := by
  simp [doubleSet,two_mul]

theorem double_square (h : IsKernel k) (hd : Apart F z) :
    Gram.square k (doubleSet hd) = (Gram.square k F + shifted k F z)/2 := by
  have ha : cross k (twoCopies hd) (twoCopies hd) =
      cross k (inPatch F) (inPatch F) + cross k (translated z F) (inPatch F) +
        (cross k (inPatch F) (translated z F) + cross k (translated z F) (translated z F)) := by
    simp only [cross,Fintype.sum_sum_type,Finset.sum_add_distrib]
    rfl
  have hh : cross k (translated z F) (translated z F) = cross k (inPatch F) (inPatch F) := by
    simp [cross,translated]
  rw [doubleSet,square_mapped,ha,cross_flip h (inPatch F) (translated z F),hh,
    Fintype.card_sum,Fintype.card_coe,Nat.cast_add,shifted]
  change _ = (cross k (inPatch F) (inPatch F) / (F.card : ℝ)^2 + _)/2
  rw [← two_mul,mul_pow,div_mul_eq_div_div]
  ring

theorem far (F : Finset Cell) : ∀ᶠ z in cofinite, Apart F z := by
  refine eventually_cofinite.mpr ((Set.finite_range (fun p : F × F => p.1.val - p.2.val)).subset ?_)
  intro z hz
  change ¬ ∀ i j : F, i.val ≠ z + j.val at hz
  push Not at hz
  obtain ⟨i,j,hij⟩ := hz
  exact ⟨(i,j),sub_eq_of_eq_add hij⟩

end XY.Square.Instrument
