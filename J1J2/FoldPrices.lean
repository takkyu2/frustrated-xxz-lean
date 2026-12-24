module

public import J1J2.FoldIndex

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

structure Prices where
  h : ℕ → ℤ
  b : ℕ → ℤ
  cap : ℤ
  err : ℕ

namespace Prices
variable (p : Prices) (a : Index n)

def label (l : List (Link n)) (i : ℕ) :=
  (p.h i == hopAt l i) && (p.b i == onsite l i)

def entry (i j : ℕ) :=
  (bif i == j then p.cap - p.b i else 0) -
    (bif active i (i ^^^ j) then p.h (i ^^^ j) else 0)

theorem entry_eq (h : scan (p.label l) n 0) (σ τ : Spin n) :
    p.entry (Sector.code σ) (Sector.code τ) = kernel l p.cap σ τ := by
  have hb := at_code h σ
  have hh := scan_at h (j:=Sector.code σ ^^^ Sector.code τ) (Nat.zero_le _)
    (by rw [zero_add]; exact xor_lt σ τ)
  simp only [label,Bool.and_eq_true,beq_iff_eq] at hb hh
  apply Int.cast_injective (α:=ℝ)
  rw [kernel_cast]
  simp only [entry,matrix,Matrix.of_apply,hb.2,hh.1,Bool.cond_eq_ite,beq_iff_eq,
    Sector.injective.eq_iff]
  split_ifs <;> push_cast <;> ring

def sum4 (s : Bits) (k : ℕ) (t : ℕ → ℤ) : ℤ :=
  (t k+sign s.x*t (k+1))+sign s.y*(t (k+2)+sign s.x*t (k+3))

def compressed (q : ℕ) (s : Bits) (i j : ℕ) : ℤ :=
  let t := fun k => p.entry (a.orbit q i 0) (a.orbit q j k)
  sum4 s 0 t + sign s.z*sum4 s 4 t

theorem compressed_eq {q d : ℕ} (hl : scan (p.label l) n 0) (ha : a.actions q d)
    (hu : a.size q ≤ 2^d) (s : Bits) (i j : ℕ) (hi : i < a.size q) (hj : j < a.size q) :
    p.compressed a q s i j = small a.catalogue (kernel l p.cap) q s i j := by
  have h0 : a.orbit q i 0 = Sector.code (a.catalogue.point q i) :=
    (a.act ha hu hi (show 0 < 8 by decide)).symm
  have h (k) (hk : k < 8) :
      p.entry (a.orbit q i 0) (a.orbit q j k) =
      kernel l p.cap (a.catalogue.point q i)
        (frameAct (a.frame q) (Index.flags k) (a.catalogue.point q j)) := by
    rw [h0,← a.act ha hu hj hk,p.entry_eq hl]
  unfold compressed sum4
  simp only [Nat.reduceAdd,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]
  rfl

end Prices

end Fold
end FrustratedXXZ
