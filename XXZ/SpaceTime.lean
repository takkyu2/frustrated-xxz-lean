module

public import XXZ.LocalCov

/-!
# Counting space and time multiplicities under the Ward estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Finset

theorem two_sides {n : ℕ} (p : Fin n) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ q : Fin n, f (Nat.dist q p) ≤ 2*∑ j ∈ range n, f j := by
  let d := fun q : Fin n => Nat.dist q p
  have h (s : Finset (Fin n)) (he : Set.InjOn d ↑s) :
      ∑ q ∈ s, f (d q) ≤ ∑ j ∈ range n, f j := by
    rw [← sum_image he]
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hf j)
    intro j hj
    obtain ⟨q,_,rfl⟩ := mem_image.mp hj
    rw [mem_range]
    unfold d Nat.dist
    omega
  rw [← sum_filter_add_sum_filter_not _ (fun q : Fin n => q ≤ p),two_mul]
  refine add_le_add (h _ ?_) (h _ ?_)
  · intro x hx y hy he
    simp only [mem_coe,mem_filter,mem_univ,true_and] at hx hy
    unfold d Nat.dist at he
    omega
  · intro x hx y hy he
    simp only [mem_coe,mem_filter,mem_univ,true_and] at hx hy
    unfold d Nat.dist at he
    omega

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    {ψ : Wave X} {T : Op X} {m N a h : ℝ} {D : I → Op X} {S : I → Finset X}

structure Sparse (S : I → Finset X) (N : ℝ) : Prop where
  pos : 0 ≤ N
  size : ∀ i, ((S i).card:ℝ) ≤ N
  incidence : ∀ f : X → ℝ, (∀ i, 0 ≤ f i) → (∑ i, ∑ x ∈ S i, f x) ≤ N * ∑ x, f x

omit [DecidableEq I] in
theorem space_time (hp : Law ψ) (hr : Plain ψ) (ht : Flow ψ T) (ha : 0 < a) (hh : 0 < h)
    (hw : ∀ i, ∀ n : ℕ, a*h*∑ k ∈ range n, ∑ j, corrY ψ (T^k) i j ≤ 2)
    (hs : Sparse S N) {n : ℕ} (v : Grid n I) :
    a * ∑ u : Grid n I, major ψ (T ^ Nat.dist (time u) (time v)) (S u.2) (S v.2) ≤
      N^2 * 4 / h := by
  have ht' (k : ℕ) := ht.pow k
  let f := fun k i => ∑ j, corrY ψ (T^k) i j
  have hf (k i) : 0 ≤ f k i := sum_nonneg fun _ _ => corrY_nonneg hp hr (ht' k) ..
  have hu (i) : a * (∑ q : Fin n, f (Nat.dist q v.1) i) ≤ 4/h := by
    rw [le_div_iff₀ hh]
    have he := mul_le_mul_of_nonneg_left (two_sides v.1 (fun k => f k i) (fun j => hf j i))
      (mul_nonneg ha.le hh.le)
    have hv : a*h*∑ k ∈ range n, f k i ≤ 2 := hw i n
    linarith only [he,hv]
  have he (k : ℕ) :
      (∑ i, major ψ (T^k) (S i) (S v.2)) ≤ N * ∑ x ∈ S v.2, f k x := by
    simp_rw [fun i => major_symm (ht' k) (S i) (S v.2)]
    unfold major
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun x _ => hs.incidence _ (fun _ => corrY_nonneg hp hr (ht' k) x _)
  rw [Fintype.sum_prod_type]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := (univ : Finset (Fin n))) fun q _ => he (Nat.dist q v.1)) ha.le).trans ?_
  rw [← mul_sum,sum_comm,mul_left_comm,mul_sum]
  have hn := hs.pos
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hu i)) hn).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hs.size _) (by positivity : 0 ≤ 4/h)) hn).trans ?_
  exact le_of_eq (by ring)

theorem measure_grid (hp : Law ψ) (hr : Plain ψ) (ht : Flow ψ T) (ha : 0 < a) (hh : 0 < h)
    (hw : ∀ i, ∀ n : ℕ, a*h*∑ k ∈ range n, ∑ j, corrY ψ (T^k) i j ≤ 2)
    (hs : Sparse S N) (hm : 0 ≤ m) (hd : ∀ i, SlopeSupport (S i) m (D i)) (n : ℕ) :
    ∃ b : Grid n I → Grid n I → ℝ, Control ψ T time (fun u => D u.2) b ∧
      ∀ v, a * ∑ u, b u v ≤ m^2 * (N^2 * 4/h) := by
  let c := fun u v : Grid n I =>
    m^2 * major ψ (T^Nat.dist (time u) (time v)) (S u.2) (S v.2)
  have hc (u v) : 0 ≤ c u v := mul_nonneg (sq_nonneg _)
    (major_nonneg hp hr (ht.pow _) _ _)
  refine ⟨fun u v => if u = v then 0 else c u v,⟨?_,by simp,?_,?_⟩,?_⟩
  · intro u v
    split
    · exact le_rfl
    · exact hc _ _
  · intro u v
    by_cases he : u = v
    · rw [he]
    rw [ite_eq_right he,ite_eq_right (Ne.symm he)]
    unfold c
    rw [Nat.dist_comm,major_symm (ht.pow _)]
  · intro u v huv
    rw [ite_eq_right huv]
    exact local_cov hp hr (ht.pow _) (hd _) (hd _) hm
  · intro v
    have he : (∑ u, if u = v then 0 else c u v) ≤ ∑ u, c u v :=
      sum_le_sum fun u _ => by split <;> simp [hc]
    refine (mul_le_mul_of_nonneg_left he ha.le).trans ?_
    unfold c
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (space_time hp hr ht ha hh hw hs v) (sq_nonneg _)

variable {t K μ E : ℝ} {L : ℕ} {φ : Wave (Site L)}

theorem source_grid (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L φ) (hr : Plain φ) {S : I → Finset (Site L)} {D : I → Op (Site L)}
    (hs : Sparse S N) (hm : 0 ≤ m) (hd : ∀ i, SlopeSupport (S i) m (D i)) :
    GridBound φ (gapOp t K μ h E L) D (m^2 * (N^2 * 4/h)) := by
  filter_upwards [ward_grid ht hk hh hg hr,self_mem_nhdsWithin] with a hw ha
  have ha' : 0 < a := ha
  apply measure_grid (source_law ht hk hh hg) hr (source_flow ht hk hg ha'.le) ha' hh _ hs hm hd
  simpa only [kernel_pow (gap_hermitian ..)] using hw

end XY.Square.Upper
