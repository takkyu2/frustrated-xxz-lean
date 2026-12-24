module

public import J1J2.MosaicBook

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {ω : State} {K t g : ℝ}


open Diamond Stencil TorusFee TorusFee.Harmonic Auxiliary

variable {w r : ℕ}


/-- The certificate states a linear identity in unmeasured four-spin
moments. The absolute coefficient sum protects all digits against carry. -/
structure Tape where
  packed : ℤ
  weight : ℤ
  ok : Bool

namespace Tape

def width : ℕ := 160
def radix : ℤ := 2^width

def single (i : Idx) (a : ℤ) : Tape :=
  ⟨shiftedZ a (width*i.val),|a|,true⟩

def zero : Tape := ⟨0,0,true⟩
def error : Tape := ⟨0,0,false⟩

def add (s t : Tape) : Tape := ⟨s.packed + t.packed,s.weight + t.weight,s.ok && t.ok⟩

def scale (a : ℤ) (s : Tape) : Tape := ⟨a*s.packed,|a| * s.weight,s.ok⟩

def closed (s : Tape) := s.ok && decide (s.packed = 0 ∧ s.weight < radix)

def Models (u : Idx → ℝ) (s : Tape) (x : ℝ) :=
  s.ok → ∃ f : Idx → ℤ, (∀ i, |f i| ≤ s.weight) ∧
    s.packed = ∑ i, f i * radix^i.val ∧ x = ∑ i, (f i:ℝ) * u i

variable {u : Idx → ℝ} {s t : Tape} {x y : ℝ}

theorem Models.check (h : Models u s x) (hc : s.closed) : x = 0 := by
  rw [closed,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨f,hf,he,hx⟩ := h hc.1
  have hz := Stencil.vanish f (B:=radix) (by unfold radix; positivity)
    (he.symm.trans hc.2.1) (fun i => (hf i).trans_lt hc.2.2)
  rw [hx]
  simp [hz]

theorem exact_single (i : Idx) (a : ℤ) :
    Models u (single i a) ((a:ℝ)*u i) := by
  intro _
  refine ⟨fun j => if i = j then a else 0,?_,?_,?_⟩
  · intro j
    dsimp [single]
    split
    · exact le_rfl
    · simp
  · simp [single,shifted_eq,radix,pow_mul,ite_mul]
  · simp [ite_mul]

theorem exact_zero : Models u zero 0 := by
  intro _
  exact ⟨fun _ => 0,by simp [zero]⟩

theorem exact_error : Models u error x := by
  intro h
  cases h

theorem Models.add (h : Models u s x) (g : Models u t y) :
    Models u (s.add t) (x+y) := by
  intro ht
  rw [Tape.add,Bool.and_eq_true] at ht
  obtain ⟨a,ha,he,hx⟩ := h ht.1
  obtain ⟨b,hb,hf,hy⟩ := g ht.2
  refine ⟨fun i => a i + b i,fun i => (abs_add_le ..).trans (add_le_add (ha i) (hb i)),?_,?_⟩
  · simp [Tape.add,he,hf,add_mul,sum_add_distrib]
  · simp [hx,hy,add_mul,sum_add_distrib]

theorem Models.scale (h : Models u s x) (a : ℤ) :
    Models u (s.scale a) ((a:ℝ)*x) := by
  intro ht
  obtain ⟨b,hb,he,hx⟩ := h ht
  refine ⟨fun i => a*b i,?_,?_,?_⟩
  · intro i
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
  · simp [Tape.scale,he,mul_assoc,Finset.mul_sum]
  · simp [hx,mul_assoc,Finset.mul_sum]

theorem Models.congr (h : Models u s x) (he : x = y) : Models u s y := he ▸ h

end Tape

end Mosaic
end FrustratedXXZ
