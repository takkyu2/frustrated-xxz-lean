module

public import J1J2.FoldCatalogue

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Fold

open Sector Diag

variable {α β : Type} {P : α → Prop} {Q : β → Prop} {ε : ℝ}

variable {n : ℕ} {l : List (Link n)} {σ τ : Spin n} {u : ℤ}

def unpack (n i : ℕ) : Spin n := fun b => i.testBit b.val

theorem unpack_code (σ : Spin n) : unpack n (Sector.code σ) = σ :=
  funext (Sector.bit σ)

def count (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => count i k + (i.testBit k).toNat

theorem count_sum (i n : ℕ) : count i n = ∑ a : Fin n, (unpack n i a).toNat := by
  induction n with
  | zero => simp [count]
  | succ n h =>
    rw [count,h,Fin.sum_univ_castSucc]
    rfl

theorem count_code (σ : Spin n) : count (Sector.code σ) n = charge σ := by
  rw [count_sum,unpack_code,charge]

structure Index (n : ℕ) where
  frame : ℕ → Frame (Spin n)
  size : ℕ → ℕ
  orbit : ℕ → ℕ → ℕ → ℕ
  index : ℕ → ℕ
  phase : ℕ → ℕ

namespace Index

variable (a : Index n)

def flags (k : ℕ) : Bits := ⟨k.testBit 0,k.testBit 1,k.testBit 2⟩

def catalogue : Catalogue n where
  frame := a.frame
  size := a.size
  point := fun q i => Fold.unpack n (a.orbit q i 0)
  index := fun i => a.index (Sector.code i)
  back := fun i => flags (a.phase (Sector.code i))

def coversAt (i : ℕ) :=
  let q := count i n
  let j := a.index i
  (Nat.ble (j+1) (a.size q)) &&
    (Sector.code (frameAct (a.frame q) (flags (a.phase i)) (a.catalogue.point q j)) == i)

theorem covers (h : scan a.coversAt n 0) : Covers a.catalogue := by
  intro σ
  have he := at_code h σ
  simp only [coversAt,count_code,Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at he
  exact ⟨he.1,Sector.injective he.2⟩

def actionAt (q j k : ℕ) :=
  Sector.code (frameAct (a.frame q) (flags k) (a.catalogue.point q j)) == a.orbit q j k

def actions (q d : ℕ) :=
  scan (fun i => bif Nat.ble (i+1) (a.size q) then scan (a.actionAt q i) 3 0 else true) d 0

theorem act {q d : ℕ} (h : a.actions q d) (hl : a.size q ≤ 2^d)
    {j k : ℕ} (hj : j < a.size q) (hk : k < 8) :
    Sector.code (frameAct (a.frame q) (flags k) (a.catalogue.point q j)) = a.orbit q j k := by
  have he := scan_at h (j:=j) (Nat.zero_le _) (by rw [zero_add]; exact hj.trans_le hl)
  have hb : Nat.ble (j+1) (a.size q) := Nat.ble_eq.mpr hj
  simp only [hb,Bool.cond_true] at he
  exact beq_iff_eq.mp (scan_at he (j:=k) (Nat.zero_le _) hk)

end Index

end Fold
end FrustratedXXZ
