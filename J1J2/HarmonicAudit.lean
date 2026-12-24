module

public import J1J2.HarmonicRows

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Harmonic

open Sharp Moment

variable {L : ℕ} {x y u v : ℝ} {d : Cell}

variable {i j n m : ℕ}

abbrev Sheet := ℕ → ℕ → ℤ

variable {N : ℕ} {a : Sheet}

def through (n : ℕ) (f : ℕ → Bool) := (List.range (n+1)).all f

theorem through_at {f : ℕ → Bool} (h : through n f) (hi : i ≤ n) : f i := by
  apply List.all_eq_true.mp h
  exact List.mem_range.mpr (by omega)

def onEdge (a : Sheet) (n : ℕ) :=
  (2*(n:ℤ)+3)*a (n+2) 0 == 4*n*a (n+1) 1 + 3*a n 2 - 2*n*a n 0

def onAxis (a : Sheet) (n : ℕ) :=
  (2*(n:ℤ)+3)*a (n+2) 1 + (2*n+1)*a n 1 == 4*(n+1)*a (n+1) 0

def inside (a : Sheet) (n m : ℕ) :=
  (2*(n:ℤ)+3)*(a (n+2) (m+2)+a (n+2) m) +
    (2*n+1)*(a n (m+2)+a n m) == 8*(n+1)*a (n+1) (m+1)

def tested (N : ℕ) (a : Sheet) :=
  through N (fun i => through i fun j => a i j == a j i) &&
    (through (N-2) (onEdge a) && through (N-2) (onAxis a) &&
      through (N-2) (fun n => through n (inside a n)))

def cast (a : Sheet) (i j : ℕ) := (a i j : ℝ)

theorem audited (h : tested N a) : Rows N (cast a) := by
  simp only [tested,Bool.and_eq_true] at h
  obtain ⟨hs,⟨he,ha⟩,ht⟩ := h
  constructor
  · intro i j hi hj
    rcases le_total j i with le|le
    · exact congrArg (Int.cast (R:=ℝ)) (beq_iff_eq.mp (through_at (through_at hs hi) le))
    have hx := through_at (through_at hs hj) le
    exact congrArg (Int.cast (R:=ℝ)) (beq_iff_eq.mp hx).symm
  · intro n _ hn
    have h := through_at he (i:=n) (by omega)
    rw [onEdge,beq_iff_eq] at h
    unfold cast
    exact_mod_cast h
  · intro n hn
    have h := through_at ha (i:=n) (by omega)
    rw [onAxis,beq_iff_eq] at h
    unfold cast
    exact_mod_cast h
  intro n m hm hn
  have h := through_at (through_at ht (i:=n) (by omega)) hm
  rw [inside,beq_iff_eq] at h
  unfold cast
  exact_mod_cast h

variable {s t : ℕ → ℕ → ℝ}

theorem Rows.add (hs : Rows N s) (ht : Rows N t) :
    Rows N (fun i j => s i j + t i j) where
  symm i j hi hj := by rw [hs.symm i j hi hj,ht.symm i j hi hj]
  edge n hn h := by linear_combination hs.edge n hn h + ht.edge n hn h
  axis n h := by linear_combination hs.axis n h + ht.axis n h
  star n m hm h := by linear_combination hs.star n m hm h + ht.star n m hm h

theorem Rows.mul (hs : Rows N s) (r : ℝ) :
    Rows N (fun i j => s i j * r) where
  symm i j hi hj := by rw [hs.symm i j hi hj]
  edge n hn h := by linear_combination r*hs.edge n hn h
  axis n h := by linear_combination r*hs.axis n h
  star n m hm h := by linear_combination r*hs.star n m hm h

end TorusFee.Harmonic
end FrustratedXXZ
