module

public import XXZ.LargeWindow

/-!
# Uniform cost for translating an entire window by one or more bonds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Gram
variable {k : Cell → ℝ} {D : ℝ} {F : Finset Cell}

theorem Bound.shift (h : Bound k D) (hF : F.Nonempty) (a : Bool) (z : Cell) :
    shifted k F z - shifted k F (z + step a) ≤ Real.sqrt D / F.card := by
  have hp : 0 < (F.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  have hh := h a (inPatch F) (translated z F) (fun _ => 1) (fun _ => 1)
  have he : edgeSum k a (inPatch F) (translated z F) (fun _ => 1) (fun _ => 1) =
      cross k (inPatch F) (translated z F) - cross k (inPatch F) (translated (z + step a) F) := by
    simp only [edgeSum,one_mul,cross,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change k (z+j.val-i.val) - k (z+j.val+step a-i.val) =
      k (z+j.val-i.val) - k (z+step a+j.val-i.val)
    rw [add_right_comm]
  rw [he] at hh
  simp only [one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] at hh
  have hd : 0 ≤ D := by
    by_contra! hd
    exact (not_lt_of_ge ((sq_nonneg _).trans hh)) (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos hd hp) hp)
  unfold shifted
  rw [← sub_div]
  field_simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hd]
  exact hh.trans_eq (by ring)

theorem Bound.travel (h : Bound k D) (hF : F.Nonempty) (a : Bool) (n : ℕ) :
    Gram.square k F - shifted k F (n • step a) ≤ n * (Real.sqrt D / F.card) := by
  induction n with
  | zero => simp [shifted_zero]
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_succ]
    linarith [h.shift hF a (n • step a)]

theorem Bound.duplicate (h : Bound k D) (hg : IsKernel k) (hF : F.Nonempty)
    (a : Bool) (n : ℕ) (hd : Apart F (n • step a)) :
    Gram.square k F ≤ Gram.square k (doubleSet hd) + n * (Real.sqrt D / F.card)/2 := by
  rw [double_square hg hd]
  linarith [h.travel hF a n]

def Inside (F : Finset Cell) (m n : ℕ) : Prop :=
  ∀ x : F, 0 ≤ x.val.1 ∧ x.val.1 < m ∧ 0 ≤ x.val.2 ∧ x.val.2 < n

theorem bounds_copies {z : Cell} (hd : Apart F z) (x : doubleSet hd) :
    ∃ i : F, x.val = i.val ∨ x.val = z + i.val := by
  obtain ⟨i,_,he⟩ := Finset.mem_map.mp x.property
  cases i with
  | inl i => exact ⟨i,Or.inl he.symm⟩
  | inr i => exact ⟨i,Or.inr he.symm⟩

theorem Inside.east {m n : ℕ} (h : Inside F m n) :
    ∃ hd : Apart F (m • step false), Inside (doubleSet hd) (2*m) n := by
  have hd : Apart F (m • step false) := by
    intro i j he
    have hh := congrArg Prod.fst he
    simp [step] at hh
    have := h i
    have := h j
    omega
  refine ⟨hd,fun x => ?_⟩
  obtain ⟨i,hi⟩ := bounds_copies hd x
  have := h i
  rcases hi with hi|hi <;> rw [hi] <;> simp [step] <;> omega

theorem Inside.north {m n : ℕ} (h : Inside F m n) :
    ∃ hd : Apart F (n • step true), Inside (doubleSet hd) m (2*n) := by
  have hd : Apart F (n • step true) := by
    intro i j he
    have hh := congrArg Prod.snd he
    simp [step] at hh
    have := h i
    have := h j
    omega
  refine ⟨hd,fun x => ?_⟩
  obtain ⟨i,hi⟩ := bounds_copies hd x
  have := h i
  rcases hi with hi|hi <;> rw [hi] <;> simp [step] <;> omega

end XY.Square.Instrument
