module

public import XXZ.Orders

/-!
# Orders for limits and the two conjugation remainders
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {v : Scale ι} {A B : v.Family} {n m : ℕ}

namespace Soft

theorem bound (h : Soft v n A) : Sized v n A := by
  obtain ⟨C,hc,h⟩ := h
  exact ⟨C,hc,h.mono fun _ hi => hi.bound⟩

theorem relax (h : Soft v n A) (hn : m ≤ n) : Soft v m A := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [h,v.range] with i hi hr
  exact hi.mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr.1.le hr.2 hn) hc)

theorem add (h : Soft v n A) (k : Soft v n B) : Soft v n (fun i => A i + B i) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,k⟩ := k
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,k] with i hi ki
  rw [add_mul]
  exact hi.plus ki

theorem neg (h : Soft v n A) : Soft v n (fun i => -A i) := by
  obtain ⟨C,hc,h⟩ := h
  exact ⟨C,hc,h.mono fun _ hi => hi.neg⟩

theorem sub (h : Soft v n A) (k : Soft v n B) : Soft v n (fun i => A i - B i) := by
  simp only [sub_eq_add_neg]; exact h.add k.neg

theorem adj (h : Soft v n A) : Soft v n (fun i => (A i)ᴴ) := by
  obtain ⟨C,hc,h⟩ := h
  exact ⟨C,hc,h.mono fun _ hi => hi.adj⟩

theorem real (h : Soft v n A) (c : ℝ) : Soft v n (fun i => c • A i) := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨|c| * C,by positivity,?_⟩
  filter_upwards [h] with i hi
  rw [mul_assoc]
  exact hi.real c

theorem ad (h : Soft v n A) (k : Soft v m B) :
    Sized v (n+m) (fun i => adOp (A i) (B i)) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,k⟩ := k
  refine ⟨2*C*D,by positivity,?_⟩
  filter_upwards [h,k] with i hi ki
  exact (hi.bracket ki).trans_eq (by rw [pow_add]; unfold volume; ring)

end Soft

theorem Tight.small_pair (ha : Tight v 1 A) (hb : Tight v 3 B) :
    ∃ d C, 0 ≤ C ∧ ∀ᶠ i in v.l, Budget d (C * v.s i^3) (B i) ∧
      ∃ a, Budget d a (A i) ∧ 16*d*a ≤ 1 := by
  obtain ⟨d,C,hc,h⟩ := ha
  obtain ⟨e,D,hd,k⟩ := hb
  refine ⟨max d e,D,hd,?_⟩
  have ht : Tendsto (fun i => 16*(max d e:ℕ)*(C * v.s i ^ 1)) v.l (𝓝 0) := by
    simpa using ((v.vanish.pow 1).const_mul C).const_mul (16*((max d e:ℕ):ℝ))
  filter_upwards [h,k,ht.eventually (gt_mem_nhds zero_lt_one)] with i hi ki li
  exact ⟨ki.mono (le_max_right _ _) le_rfl,_,hi.mono (le_max_left _ _) le_rfl,le_of_lt li⟩

theorem Tight.turn (ha : Tight v 1 A) (hb : Tight v 1 B) :
    Soft v 3 (fun i => turn (A i) (B i) (A i) - B i - (1/2:ℝ) • adOp (A i) (B i)) := by
  obtain ⟨d,C,hc,h⟩ := ha.small_pair (ha.ad (ha.ad hb))
  refine ⟨2*((d:ℝ)+1)*C,by positivity,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨h₁,a,h₂,he⟩ := hi
  simpa only [mul_assoc] using turn_bound (B := B i) h₂ h₁ he

theorem Tight.conjugate (ha : Tight v 1 A) (hb : Tight v 0 B) :
    Soft v 3 (fun i => exp (A i) * B i * exp (-(A i)) - B i - adOp (A i) (B i) -
      (1/2:ℝ) • adOp (A i) (adOp (A i) (B i))) := by
  obtain ⟨d,C,hc,h⟩ := ha.small_pair (ha.ad (ha.ad (ha.ad hb)))
  refine ⟨2*((d:ℝ)+1)*C,by positivity,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨h₁,a,h₂,he⟩ := hi
  simpa only [mul_assoc] using cubic (B := B i) h₂ h₁ he

end XY.Square.Pulse
