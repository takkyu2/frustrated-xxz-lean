module

public import J1J2.SeamMotion
public import J1J2.SeamTransfer

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

open XY.Square XY.Square.Neel

open Trial.Double

open Letter

open Lane


structure Digits (n : ℕ) where
  fmt : Layout
  scale : ℕ
  mass : ℕ → ℕ
  rows : ℕ → ℕ → ℕ
  cols : ℕ → ℕ → ℕ
  wt : ℕ → ℕ → ℕ

namespace Digits

variable {n : ℕ} (d : Digits n)

def whole (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && whole f n

theorem from_whole {f : ℕ → Bool} (h : whole f n) {k : ℕ} (hk : k < n) : f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [whole,Bool.and_eq_true] at h
    by_cases he : k=n
    · exact he ▸ h.1
    exact ih h.2 (by omega)

def entry (q i j : ℕ) := get d.fmt (d.rows q i) j

def audit (q i j : ℕ) : Bool :=
  d.entry q i j == negFlag q * d.entry (q%16) i j &&
  get d.fmt (d.cols q j) i == d.entry q i j &&
  get d.fmt (d.wt q j) i == (d.mass i:ℤ) * d.entry q i j

def auditAt (q : ℕ) := whole (fun i => whole (d.audit q i) n) n

def consistent := whole d.auditAt 32

def amps (σ : Config Row) : Strip.Mat (Fin n) :=
  Matrix.of fun i j => (d.entry (boardBits.symm σ).val i.val j.val : ℝ)/d.scale

def prob (i : Fin n) : ℝ := (d.mass i.val:ℝ) / d.scale

def left (code i j : ℕ) :=
  blockDot d.fmt 16 n (fun q => d.cols (atKey code q) i) (fun q => d.wt q j)

def right (code i j : ℕ) :=
  blockDot d.fmt 16 n (fun q => d.rows (atKey code q) i) (fun q => d.rows q j)

structure Good : Prop where
  packed : d.consistent
  space : fits d.fmt (16*n)
  pos : 0 < d.scale

variable {d}

theorem Good.entries (hd : d.Good) (q : ℕ) (hq : q < 32) (i j : Fin n) :
    d.entry q i j = negFlag q * d.entry (q%16) i j ∧
    get d.fmt (d.cols q j) i = d.entry q i j ∧
    get d.fmt (d.wt q j) i = (d.mass i.val:ℤ) * d.entry q i j := by
  have h := from_whole (from_whole (from_whole hd.packed hq) i.isLt) j.isLt
  simpa only [audit,Bool.and_eq_true,beq_iff_eq,and_assoc] using h

theorem Good.read_entry (hd : d.Good) (q : ℕ) (hq : q < 32) (i j : Fin n) :
    (d.entry q i j : ℝ) = (negFlag q:ℝ) * d.scale * d.amps (read q) i j := by
  have hh : ∀ k : Fin 32, ∀ u, read (k.val%16) u = read k u := by decide +kernel
  let a : Fin 16 := ⟨q%16,by omega⟩
  have hb : boardBits a = read q := funext (hh ⟨q,hq⟩)
  have hp : (d.scale : ℝ) ≠ 0 := by exact_mod_cast hd.pos.ne'
  rw [amps,Matrix.of_apply,← hb,boardBits.symm_apply_apply,(hd.entries q hq i j).1,Int.cast_mul]
  change _ = _ * ((d.entry (q%16) i j : ℝ)/d.scale)
  field_simp

theorem Good.base (hd : d.Good) (q : Fin 16) (i j : Fin n) :
    (d.entry q i j : ℝ) = d.scale * d.amps (boardBits q) i j := by
  have hm : ∀ k : Fin 16, negFlag k = 1 := by decide +kernel
  rw [hd.read_entry q (by omega),hm,Int.cast_one,one_mul]
  rfl

theorem Good.shifted (hd : d.Good) (w : Strand) (q : Fin 16) (i j : Fin n) :
    (d.entry (atKey (key w) q) i j : ℝ) =
      (factor w (boardBits q):ℝ) * d.scale * d.amps (flipped w (boardBits q)) i j := by
  obtain ⟨ha,hb,hc⟩ := move_ok w q
  rw [key_ok,hd.read_entry _ ha,hb,hc]

end Digits

end Seam

end FrustratedXXZ
