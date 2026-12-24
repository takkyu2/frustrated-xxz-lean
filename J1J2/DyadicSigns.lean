module

public import J1J2.DyadicMass

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Dyadic

open XY XY.Square XY.Square.Instrument Gram Finset

variable {k : Cell → ℝ} {D : ℝ} {F : Finset Cell} {m n : ℕ} {a : Bool}


def EvenKernel (k : Cell → ℝ) : Prop := ∀ x y, k (x-y) = k (y-x)

theorem original (h : IsKernel k) : EvenKernel k := by
  intro x y
  let pt (z : Cell) : Unit ↪ Cell := ⟨fun _ => z,fun _ _ _ => Subsingleton.elim _ _⟩
  simpa [cross,pt] using! cross_flip h (pt x) (pt y)

theorem reverse (h : EvenKernel k) {X Y : Type} [Fintype X] [Fintype Y]
    (u : X ↪ Cell) (v : Y ↪ Cell) : cross k v u = cross k u v := by
  unfold cross
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h _ _

theorem doubles {z : Cell} (h : EvenKernel k) (hd : Apart F z) :
    Gram.square k (doubleSet hd) = (Gram.square k F + shifted k F z)/2 := by
  have ha : cross k (twoCopies hd) (twoCopies hd) =
      cross k (inPatch F) (inPatch F) + cross k (translated z F) (inPatch F) +
        (cross k (inPatch F) (translated z F) + cross k (translated z F) (translated z F)) := by
    simp only [cross,Fintype.sum_sum_type,sum_add_distrib]
    rfl
  have hh : cross k (translated z F) (translated z F) = cross k (inPatch F) (inPatch F) := by
    simp [cross,translated]
  rw [doubleSet,square_mapped,ha,reverse h (inPatch F) (translated z F),hh,
    Fintype.card_sum,Fintype.card_coe,Nat.cast_add,Instrument.shifted]
  change _ = (cross k (inPatch F) (inPatch F) / (F.card : ℝ)^2 + _)/2
  rw [← two_mul,mul_pow,div_mul_eq_div_div]
  ring

theorem line (F : Finset Cell) (a : Bool) (m : ℕ) (f : Cell → ℝ) :
    (∑ y : cover F a m, mass F a m y * (f y - f (y+step a))) =
      (∑ i : F, f i) - ∑ i : F, f (m • step a+i.val) := by
  rw [collapse F a m (fun y => f y - f (y+step a))]
  simp only [row,sum_map]
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he := sum_range_sub' (fun r => f (r • step a+i.val)) m
  simpa only [translated,inPatch,Function.Embedding.coeFn_mk,succ_nsmul,
    add_right_comm _ (step a),zero_smul,zero_add] using! he

def signs (F : Finset Cell) : F ⊕ F → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

theorem signs_norm (F : Finset Cell) :
    (∑ i, (signs F i)^2) = 2*(F.card:ℝ) := by
  simp [signs,Fintype.sum_sum_type,two_mul]

theorem row_sum (k : Cell → ℝ) (F : Finset Cell) (a : Bool) (m : ℕ)
    {I : Type} [Fintype I] (p : I ↪ Cell) :
    edgeSum k a p (inPatch (cover F a m)) (fun _ => 1) (fun y => mass F a m y) =
      cross k p (inPatch F) - cross k p (translated (m • step a) F) := by
  rw [edgeSum,cross,cross,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [one_mul]
  exact line F a m (fun y => k (y - p i))

/-- Apply the gradient estimate once to the difference of the two end windows
and the complete sum of translated windows. -/
theorem signed (h : EvenKernel k) (hd : Apart F (m • step a)) :
    edgeSum k a (twoCopies hd) (inPatch (cover F a m)) (signs F) (fun y => mass F a m y) =
      2*(cross k (inPatch F) (inPatch F) - cross k (inPatch F) (translated (m • step a) F)) := by
  have hs :
      edgeSum k a (twoCopies hd) (inPatch (cover F a m)) (signs F) (fun y => mass F a m y) =
      edgeSum k a (inPatch F) (inPatch (cover F a m)) (fun _ => 1) (fun y => mass F a m y) -
      edgeSum k a (translated (m • step a) F) (inPatch (cover F a m))
        (fun _ => 1) (fun y => mass F a m y) := by
    simp [edgeSum,Fintype.sum_sum_type,twoCopies,signs,neg_mul,sub_eq_add_neg]
  have ht : cross k (translated (m • step a) F) (translated (m • step a) F) =
      cross k (inPatch F) (inPatch F) := by simp [cross,translated]
  rw [hs,row_sum,row_sum,ht,reverse h (inPatch F) (translated (m • step a) F)]
  ring

end FrustratedXXZ.Dyadic
