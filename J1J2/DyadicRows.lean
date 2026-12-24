module

public import XXZ.Doubling

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Dyadic

open XY XY.Square XY.Square.Instrument Gram Finset

variable {k : Cell → ℝ} {D : ℝ} {F : Finset Cell} {m n : ℕ} {a : Bool}

def coord (a : Bool) (x : Cell) : ℤ := if a then x.2 else x.1

def Span (F : Finset Cell) (a : Bool) (m n : ℕ) : Prop :=
  ∀ x : F, 0 ≤ coord a x ∧ coord a x < m ∧ 0 ≤ coord (!a) x ∧ coord (!a) x < n

def row (F : Finset Cell) (a : Bool) (r : ℕ) :=
  Finset.univ.map (translated (r • step a) F)

theorem letters {r : ℕ} (h : Span F a m n) {x : Cell} (hx : x ∈ row F a r) :
    (r:ℤ) ≤ coord a x ∧ coord a x < r + (m:ℤ) ∧
    0 ≤ coord (!a) x ∧ coord (!a) x < n := by
  obtain ⟨y,_,rfl⟩ := mem_map.mp hx
  have hh := h y
  cases a <;> simp [translated,inPatch,coord,step] at hh ⊢ <;> omega

theorem overlap (h : Span F a m n) (r s : ℕ) :
    (row F a r ∩ row F a s).card ≤ (m - ((r:ℤ)-s).natAbs)*n := by
  let f (x : Cell) := ((coord a x - max (r:ℤ) s).toNat,(coord (!a) x).toNat)
  have hp : (row F a r ∩ row F a s).card ≤
      (range (m-((r:ℤ)-s).natAbs) ×ˢ range n).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨hr,hs⟩ := mem_inter.mp hx
      have hl := letters h hr
      have hu := letters h hs
      simp only [SetLike.mem_coe,mem_product,mem_range,f]
      omega
    · intro x hx y hy he
      obtain ⟨hr,hs⟩ := mem_inter.mp hx
      obtain ⟨ht,hu⟩ := mem_inter.mp hy
      have h₁ := letters h hr
      have h₂ := letters h hs
      have h₃ := letters h ht
      have h₄ := letters h hu
      simp only [f,Prod.mk.injEq] at he
      have hq : coord a x = coord a y ∧ coord (!a) x = coord (!a) y := by omega
      cases a <;> simp [coord] at hq <;> exact Prod.ext (by tauto) (by tauto)
  simpa using hp

theorem row_cost (m : ℕ) :
    ∑ r ∈ range m, |(r:ℝ)-m| = (m:ℝ)*((m:ℝ)+1)/2 := by
  have hid (n : ℕ) : ∑ r ∈ range n, (r:ℝ) = n*((n:ℝ)-1)/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  have he (r : ℕ) (hr : r ∈ range m) : |(r:ℝ)-m| = m-(r:ℝ) := by
    have hl : (r:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hr).le
    rw [abs_of_nonpos (sub_nonpos.mpr hl),neg_sub]
  rw [sum_congr rfl he,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,hid]
  ring

theorem distance_cost (m : ℕ) :
    ∑ r ∈ range m, ∑ s ∈ range m, |(r:ℝ)-s| = m*((m:ℝ)^2-1)/3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : ∑ s ∈ range m, |(m:ℝ)-s| = (m:ℝ)*((m:ℝ)+1)/2 := by
      simpa only [abs_sub_comm (m:ℝ)] using row_cost m
    simp only [sum_range_succ,sum_add_distrib,ih,row_cost,he,sub_self,abs_zero,Nat.cast_succ]
    ring

end FrustratedXXZ.Dyadic
