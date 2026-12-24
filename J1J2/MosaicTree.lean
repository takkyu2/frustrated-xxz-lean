module

public import J1J2.MosaicBucket

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}

open Stencil

variable {w z : ℕ}


/-- The key is the set of spins flipped by a Pauli string. A leaf can
use a smaller support for the sign character than the full cluster. -/
inductive Tree
  | leaf (x mask : ℕ) (b : Bucket)
  | fork (key : ℕ) (l r : Tree)

namespace Tree

def list : Tree → Series
  | .leaf x _ b => Bucket.series x b
  | .fork _ l r => l.list ++ r.list

def look (n w a j : ℕ) : Tree → ℤ
  | .leaf x mask b =>
    bif a == x then Bucket.read b n w (mask &&& j) else 0
  | .fork k l r => bif Nat.blt a k then look n w a j l else look n w a j r

def ready (n w lo hi : ℕ) : Tree → Bool
  | .leaf x mask b =>
    decide (lo ≤ x ∧ x < hi ∧ Bucket.norm b < Bucket.bias w ∧
      (∀ a ∈ b, a.bits &&& mask = a.bits) ∧ Valid (Bucket.series x b) n)
  | .fork k l r =>
    Nat.ble lo k && Nat.ble k hi && ready n w lo k l && ready n w k hi r

theorem ready_spec {t : Tree} {lo hi : ℕ} (hw : 0 < w) (h : ready n w lo hi t) :
    Valid t.list n ∧ ∀ σ τ : Spin n,
    raw t.list σ τ = look n w (code σ ^^^ code τ) (code τ) t ∧
    (code σ ^^^ code τ < lo ∨ hi ≤ code σ ^^^ code τ → raw t.list σ τ = 0) := by
  induction t generalizing lo hi with
  | leaf x mask b =>
    rw [ready,decide_eq_true_eq] at h
    obtain ⟨hl,hu,hb,hm,hv⟩ := h
    refine ⟨hv, fun σ τ => ?_⟩
    rw [list,Bucket.raw_eq]
    simp only [look,Bool.cond_eq_ite,beq_iff_eq]
    have ht : mask &&& code τ < 2^n := (Nat.and_le_right ..).trans_lt (code_lt τ)
    rw [Bucket.extract b hw hb ht,Bucket.masked b hm]
    refine ⟨rfl,fun ha => ite_eq_right ?_⟩
    omega
  | fork k l r il ir =>
    simp only [ready,Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨⟨⟨hl,hu⟩,hla⟩,hra⟩ := h
    obtain ⟨hvl,el⟩ := il hla
    obtain ⟨hvr,er⟩ := ir hra
    refine ⟨?_,fun σ τ => ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact hvl _ ha
      exact hvr _ ha
    rw [list,show raw (l.list ++ r.list) σ τ = raw l.list σ τ + raw r.list σ τ by simp [raw]]
    obtain ⟨ol,zl⟩ := el σ τ
    obtain ⟨or',zr⟩ := er σ τ
    constructor
    · simp only [look,Bool.cond_eq_ite,Nat.blt_eq]
      split
      next hx => rw [zr (Or.inl hx),add_zero,ol]
      next hx => rw [zl (Or.inr (le_of_not_gt hx)),zero_add,or']
    intro ha
    rw [zl (by omega),zr (by omega),add_zero]

def form (t : Tree) (n w err : ℕ) : Form n :=
  ⟨cell t.list,fun i j =>
    bif count i n == count j n then look n w (i ^^^ j) j t else 0,err⟩

theorem sound {t : Tree} (hw : 0 < w) (h : ready n w 0 (2^n) t) (err : ℕ) :
    Sound (t.form n w err) := by
  obtain ⟨hv,ht⟩ := ready_spec hw h
  constructor
  · intro σ τ
    simp only [form,count_code,Bool.cond_eq_ite,beq_iff_eq,cell,(ht σ τ).1]
  · intro σ τ hn
    exact ite_eq_right hn
  exact hv.inverted

end Tree

end Mosaic
end FrustratedXXZ
