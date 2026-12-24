module

public import J1J2.HarmonicAudit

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

/-- Integer coefficient columns encoding the two short-range moments and one high-mode term. -/
structure Bank where
  N : ℕ
  D : ℤ
  a : Sheet
  b : Sheet
  c : Sheet

namespace Bank

variable (p : Bank)

def valueAt (z : ℝ) (i j : ℕ) :=
  (p.a i j : ℝ)*entry 0 0 + (p.b i j : ℝ)*entry 2 0 + (p.c i j : ℝ)*z

def start : Bool :=
  decide (0 < p.D) && (p.a 0 0 == p.D) && (p.b 0 0 == 0) && (p.c 0 0 == 0) &&
  (p.a 1 0 == 0) && (p.b 1 0 == 0) && (p.c 1 0 == 0) &&
  (p.a 2 0 == -p.D) && (p.b 2 0 == 2*p.D) && (p.c 2 0 == 0) &&
  (p.c 1 1 != 0) &&
  (p.a p.N p.N == 0) && (p.b p.N p.N == 0) && (p.c p.N p.N == p.D)

structure Ready : Prop where
  beginAt : p.start
  one : tested p.N p.a
  two : tested p.N p.b
  three : tested p.N p.c

variable {p}

theorem Ready.pos (h : p.Ready) : 0 < (p.D:ℝ) := by
  have hs := h.beginAt
  simp only [start,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hs
  exact_mod_cast h1

theorem Ready.rows (h : p.Ready) (z : ℝ) : Rows p.N (p.valueAt z) :=
  (((audited h.one).mul (entry 0 0)).add ((audited h.two).mul (entry 2 0))).add
    ((audited h.three).mul z)

theorem Ready.eq (h : p.Ready) (hi : i ≤ p.N) (hj : j ≤ p.N) :
    p.valueAt (coef p.N p.N) i j = coef i j * p.D := by
  have hs := h.beginAt
  simp only [start,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,a0⟩,b0⟩,c0⟩,a1⟩,b1⟩,c1⟩,a2⟩,b2⟩,c2⟩,hc⟩,an⟩,bn⟩,cn⟩
  let z := (coef 1 1*p.D-(p.a 1 1:ℝ)*entry 0 0-(p.b 1 1:ℝ)*entry 2 0)/(p.c 1 1:ℝ)
  have hx : (p.c 1 1:ℝ) ≠ 0 := by exact_mod_cast hc
  have ht (i j : ℕ) (hi : i ≤ p.N) (hj : j ≤ p.N) :
      p.valueAt z i j = coef i j*p.D := by
    apply (h.rows z).agree ((rows_coef p.N).mul (p.D:ℝ)) _ _ _ _ hi hj
    · rw [valueAt,a0,b0,c0,show coef 0 0 = entry 0 0 by rfl]
      push_cast
      ring
    · rw [valueAt,a1,b1,c1,first_zero]
      simp
    · rw [valueAt]
      unfold z
      rw [mul_div_cancel₀ _ hx]
      ring
    rw [valueAt,a2,b2,c2,two_zero]
    push_cast
    ring
  have hN := ht p.N p.N le_rfl le_rfl
  rw [valueAt,an,bn,cn] at hN
  push_cast at hN
  have hz : z = coef p.N p.N :=
    mul_right_cancel₀ h.pos.ne' (by linarith only [hN] : z*p.D = coef p.N p.N*p.D)
  rw [← hz]
  exact ht i j hi hj

end Bank

end TorusFee.Harmonic
end FrustratedXXZ
