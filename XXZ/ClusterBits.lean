module

public import XXZ.ClusterRows
public import XXZ.Star
public import XXZ.Weighted

/-!
# Relating the checked rows to permutations of occupation words
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

-- Only these two declarations from XXZ.Grid are needed for the twelve-site test.
namespace XY.Square.Price

def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack f n ||| (if f n then 2^n else 0)

theorem pack_bit (f : ℕ → Bool) (n i : ℕ) :
    (pack f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_or,ih]
    by_cases h : n = i
    · subst i; cases hf : f n <;> simp
    · simp only [show i < n+1 ↔ i < n by omega]
      cases hf : f n <;> simp [h]

end XY.Square.Price

namespace XY.Square.Cluster

open Finset Diag

variable {m : Table Node} {ω : State} {σ : Config Node} {e : Bond}

theorem leaf (n k i : ℕ) (hi : k ≤ i) (hh : i < k+2^n) (hb : batch n k = true) :
    test i = true := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero] at hh
    rw [show i = k by omega]
    exact hb
  | succ n ih =>
    rw [batch,Bool.and_eq_true] at hb
    rw [pow_succ] at hh
    rcases lt_or_ge i (k+2^n) with h|h
    · exact ih k hi h hb.1
    · exact ih _ h (by omega) hb.2

def code (σ : Config Node) := Price.pack (fun i => σ (Fin.ofNat 12 i)) 12

theorem bit (σ : Config Node) (i : Node) :
    (code σ).testBit i.val = σ i := by
  have he : Fin.ofNat 12 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [code,Price.pack_bit,decide_eq_true i.isLt,Bool.true_and,he]

theorem checked (σ : Config Node) :
    1 ≤ witness (code σ) ∧ 2*(hops (code σ) + increase (code σ) * witness (code σ)) ≤
      (1943 + 2*decrease (code σ)) * witness (code σ) := by
  have ht : code σ ≤ 2^12-1 := by
    apply Nat.le_of_testBit
    intro i hi
    simp only [code,Price.pack_bit,Bool.and_eq_true,decide_eq_true_eq] at hi
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true hi.1]
  exact (by simpa only [test,Bool.and_eq_true,Nat.ble_eq] using
    (leaf 12 0 _ (Nat.zero_le _) (by omega : code σ < 0+2^12) allRows))

theorem bits (σ : Config Node) (e : Bond) :
    different (code σ) e = true ↔ σ e.1 ≠ σ e.2 := by
  simp only [different,bit]
  cases σ e.1 <;> cases σ e.2 <;> simp

theorem alter (hd : σ e.1 ≠ σ e.2) :
    change (code σ) e = code (Diag.flip e.1 e.2 σ) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((code σ ^^^ (1 <<< e.1.val)) ^^^ (1 <<< e.2.val)).testBit i = _
  simp only [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
  by_cases h : i < 12
  · let x : Node := ⟨i,h⟩
    have hb (τ : Config Node) : (code τ).testBit i = τ x := bit _ x
    rw [hb,hb]
    change _ = σ (Equiv.swap e.1 e.2 x)
    change (Bool.xor (Bool.xor (σ x) (decide (e.1.val = x.val))) (decide (e.2.val = x.val))) = _
    have hn : e.1 ≠ e.2 := fun he => hd (congrArg σ he)
    by_cases h1 : x = e.1
    · rw [h1,Equiv.swap_apply_left]
      simp [show e.2.val ≠ e.1.val from fun ha => hn (Fin.ext ha.symm)]
      revert hd; cases σ e.1 <;> cases σ e.2 <;> simp
    by_cases h2 : x = e.2
    · rw [h2,Equiv.swap_apply_right]
      simp [show e.1.val ≠ e.2.val from fun ha => hn (Fin.ext ha)]
      revert hd; cases σ e.1 <;> cases σ e.2 <;> simp
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp [show e.1.val ≠ x.val from fun ha => h1 (Fin.ext ha.symm),
      show e.2.val ≠ x.val from fun ha => h2 (Fin.ext ha.symm)]
  simp [code,Price.pack_bit,h,show e.1.val ≠ i by omega,show e.2.val ≠ i by omega]

end XY.Square.Cluster
