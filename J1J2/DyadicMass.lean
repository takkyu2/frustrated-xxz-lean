module

public import J1J2.DyadicRows

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Dyadic

open XY XY.Square XY.Square.Instrument Gram Finset

variable {k : Cell → ℝ} {D : ℝ} {F : Finset Cell} {m n : ℕ} {a : Bool}

def cover (F : Finset Cell) (a : Bool) (m : ℕ) :=
  (range m).biUnion (row F a)

def mass (F : Finset Cell) (a : Bool) (m : ℕ) (y : Cell) : ℝ :=
  ∑ r ∈ range m, if y ∈ row F a r then 1 else 0

theorem collapse (F : Finset Cell) (a : Bool) (m : ℕ) (f : Cell → ℝ) :
    (∑ y : cover F a m, mass F a m y * f y) =
      ∑ r ∈ range m, ∑ y ∈ row F a r, f y := by
  rw [sum_coe_sort (cover F a m) (fun y => mass F a m y * f y)]
  simp only [mass,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [← sum_filter]
  have he : {y ∈ cover F a m | y ∈ row F a r} = row F a r := by
    ext y
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨mem_biUnion.mpr ⟨r,hr,h⟩,h⟩⟩
  rw [he]

theorem cost_eq (F : Finset Cell) (a : Bool) (m : ℕ) :
    (∑ y : cover F a m, (mass F a m y)^2) =
      ∑ r ∈ range m, ∑ s ∈ range m, ((row F a r ∩ row F a s).card:ℝ) := by
  simp only [sq]
  rw [collapse F a m (mass F a m)]
  apply sum_congr rfl
  intro r _
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_boole,filter_mem_eq_inter]

theorem norm (h : Span F a m n) :
    (∑ y : cover F a m, (mass F a m y)^2) ≤
      (m:ℝ)*n*(2*(m:ℝ)^2+1)/3 := by
  rw [cost_eq]
  apply le_trans (b:=∑ r ∈ range m, ∑ s ∈ range m, ((m:ℝ)-|(r:ℝ)-s|)*n)
  · refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
    have hm := overlap h r s
    have hu : ((r:ℤ)-s).natAbs ≤ m := by
      simp only [mem_range] at hr hs
      omega
    have hc : ((row F a r ∩ row F a s).card:ℝ) ≤
        (((m-((r:ℤ)-s).natAbs)*n:ℕ):ℝ) := by exact_mod_cast hm
    have he : (((r:ℤ)-s).natAbs:ℝ) = |(r:ℝ)-s| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,
        Int.cast_natCast,Int.cast_natCast]
    rw [Nat.cast_mul,Nat.cast_sub hu,he] at hc
    exact hc
  simp only [← sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,distance_cost]
  exact le_of_eq (by ring)

end FrustratedXXZ.Dyadic
