module

public import J1J2.DyadicSigns

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Dyadic

open XY XY.Square XY.Square.Instrument Gram Finset

variable {k : Cell → ℝ} {D : ℝ} {F : Finset Cell} {m n : ℕ} {a : Bool}

/-- Decay-rate threshold valid across all dyadic scales at or beyond r. -/
def Rate (D A : ℝ) (r : ℕ) : Prop :=
  ∀ m : ℕ, r ≤ m → D * (2*(m:ℝ)^2+1) ≤ 6*A^2*(m:ℝ)^2

theorem rate {A : ℝ} {r : ℕ} (h : D * (2*(r:ℝ)^2+1) ≤ 6*A^2*(r:ℝ)^2)
    (h' : 2*D ≤ 6*A^2) : Rate D A r := by
  intro m hm
  have hm' : (r:ℝ)^2 ≤ (m:ℝ)^2 := by gcongr
  linarith only [h,mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hm')]

variable {A : ℝ} {r : ℕ}

theorem duplicate (h : Bound k D) (hg : EvenKernel k) (hd : 0 ≤ D) (ha : 0 ≤ A)
    (hr : Rate D A r) (hl : r ≤ m) (hp : F.Nonempty)
    (hF : Span F a m n) (hc : F.card = m*n) (ht : Apart F (m • step a)) :
    Gram.square k F ≤ Gram.square k (doubleSet ht) + m*(A / F.card)/2 := by
  have hC : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr hp
  have he := h a (twoCopies ht) (inPatch (cover F a m)) (signs F) (fun y => mass F a m y)
  rw [signed hg,signs_norm] at he
  have hw := norm hF
  rw [← Nat.cast_mul,← hc] at hw
  let X := cross k (inPatch F) (inPatch F) - cross k (inPatch F) (translated (m • step a) F)
  have hx : X ≤ (F.card:ℝ) * (m*A) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hj := he.trans (mul_le_mul_of_nonneg_left hw (by positivity))
    have hz := mul_le_mul_of_nonneg_left (hr m hl) (sq_nonneg (F.card:ℝ))
    unfold X
    linarith only [hj,hz]
  rw [doubles hg ht]
  suffices Gram.square k F - shifted k F (m • step a) ≤ m*(A/F.card) by linarith
  change _ / (F.card:ℝ)^2 - _ / (F.card:ℝ)^2 ≤ _
  rw [← sub_div]
  unfold X at hx
  field_simp
  simpa only [mul_assoc] using! hx

end FrustratedXXZ.Dyadic
