module

public import XXZ.Sheet.Gram.Fast
public import Mathlib

/-!
# Correctness of the lane reversal

A repeated mask keeps the lower half of every pair of adjacent blocks.
The exchange lemma tracks one bit at an arbitrary position in each half.
Induction on the number of stages then reverses the lanes, preserving
the order of the bits within each lane.
-/

@[expose] public section

namespace SquareBand.Gram

private def series (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + 2^b * series b n

private theorem series_eq (b n : ℕ) :
    (2^b-1) * series b n + 1 = 2^(b*n) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    have hp : 1 ≤ 2^b := Nat.one_le_pow _ _ (by decide)
    rw [series]
    calc
      _ = (2^b-1+1) + 2^b * ((2^b-1)*series b n) := by ring
      _ = 2^b * ((2^b-1)*series b n + 1) := by rw [Nat.sub_add_cancel hp]; ring
      _ = _ := by rw [ih, ← pow_add]; congr 1; ring

private theorem spaced_eq {b : ℕ} (hb : 0 < b) (n : ℕ) :
    spaced b n = series b n := by
  simp only [spaced, Nat.shiftLeft_eq, one_mul]
  apply Nat.div_eq_of_eq_mul_right
  · have : 1 < (2:ℕ)^b := one_lt_pow₀ (by decide) hb.ne'
    omega
  · rw [← series_eq, Nat.add_sub_cancel]

theorem mask_succ {b : ℕ} (hb : 0 < b) (w n : ℕ) :
    mask w b (n+1) = (2^w-1) + 2^b * mask w b n := by
  simp only [mask, spaced_eq hb, series, Nat.shiftLeft_eq, one_mul]
  ring

theorem mask_test {w b n i j : ℕ} (h : w ≤ b) (hi : i < n) (hj : j < b) :
    (mask w b n).testBit (i*b+j) = decide (j < w) := by
  have hp : 2^w-1 < (2:ℕ)^b :=
    lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
      (Nat.pow_le_pow_right (by decide) h)
  have hb : 0 < b := by omega
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [mask_succ hb, zero_mul, zero_add]
      have ht := Nat.testBit_mod_two_pow ((2^w-1) + 2^b * mask w b n) b j
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp, Nat.testBit_two_pow_sub_one,
        decide_eq_true hj, Bool.true_and] at ht
      exact ht.symm
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [mask_succ hb, Nat.succ_mul, add_right_comm, Nat.testBit_add, Nat.add_mul_div_left
        _ _ (by positivity), Nat.div_eq_of_lt hp, zero_add]
      exact ih (by omega)

theorem exchange_low {m c q j : ℕ} (hq : q < c) (hj : j < m) (x : ℕ) :
    (exchange m c x).testBit (q*(2*m)+j) = x.testBit (q*(2*m)+m+j) := by
  have hm := mask_test (by omega : m ≤ 2*m) hq (by omega : j < 2*m)
  rw [decide_eq_true hj] at hm
  have hz : ((x &&& mask m (2*m) c) <<< m).testBit (q*(2*m)+j) = false := by
    rw [Nat.testBit_shiftLeft, Nat.testBit_and]
    cases q with
    | zero => simp [not_le.mpr hj]
    | succ q =>
      have he : (q+1)*(2*m)+j-m = q*(2*m)+(m+j) := by rw [Nat.succ_mul]; omega
      rw [he, mask_test (by omega : m ≤ 2*m) (by omega : q < c) (by omega : m+j < 2*m),
        decide_eq_false (by omega : ¬m+j < m), Bool.and_false, Bool.and_false]
  rw [exchange, Nat.testBit_or, hz, Bool.false_or, Nat.testBit_and, hm, Bool.and_true,
    Nat.testBit_shiftRight]
  congr 1
  ring

theorem exchange_high {m c q j : ℕ} (hq : q < c) (hj : j < m) (x : ℕ) :
    (exchange m c x).testBit (q*(2*m)+m+j) = x.testBit (q*(2*m)+j) := by
  have hm := mask_test (by omega : m ≤ 2*m) hq (by omega : j < 2*m)
  have hn := mask_test (by omega : m ≤ 2*m) hq (by omega : m+j < 2*m)
  rw [decide_eq_true hj] at hm
  rw [decide_eq_false (by omega : ¬m+j < m), ← add_assoc] at hn
  rw [exchange, Nat.testBit_or, Nat.testBit_and, hn, Bool.and_false, Bool.or_false,
    Nat.testBit_shiftLeft, decide_eq_true (by omega : q*(2*m)+m+j ≥ m),
    Bool.true_and, show q*(2*m)+m+j-m = q*(2*m)+j by omega, Nat.testBit_and, hm, Bool.and_true]

theorem reverse_test {b d c q i j : ℕ} (hq : q < c) (hi : i < 2^d) (hj : j < b) (x : ℕ) :
    (reverseLanes b d c x).testBit ((q*2^d+i)*b+j) =
      x.testBit ((q*2^d+(2^d-1-i))*b+j) := by
  induction d generalizing c q i with
  | zero =>
    have hz : i = 0 := by simpa using hi
    simp only [reverseLanes, pow_zero, hz, Nat.sub_self]
  | succ d ih =>
    rw [reverseLanes]
    rw [pow_succ] at hi ⊢
    rcases lt_or_ge i (2^d) with h | h
    · have hj' : i*b+j < 2^d*b := by
        have hp := Nat.mul_le_mul_right b h
        rw [Nat.succ_mul] at hp
        omega
      rw [show (q*(2^d*2)+i)*b+j = q*(2*(2^d*b))+(i*b+j) by ring,
        exchange_low hq hj', show q*(2*(2^d*b))+2^d*b+(i*b+j) = ((2*q+1)*2^d+i)*b+j by ring,
        ih (by omega : 2*q+1 < 2*c) h]
      congr 1
      rw [show 2^d*2-1-i = 2^d+(2^d-1-i) by omega]
      ring
    · let v := i-2^d
      have h' : v < 2^d := by unfold v; omega
      have hv : i = 2^d+v := by unfold v; omega
      have hj' : v*b+j < 2^d*b := by
        have hp := Nat.mul_le_mul_right b h'
        rw [Nat.succ_mul] at hp
        omega
      rw [hv, show (q*(2^d*2)+(2^d+v))*b+j = q*(2*(2^d*b))+2^d*b+(v*b+j) by ring,
        exchange_high hq hj', show q*(2*(2^d*b))+(v*b+j) = (2*q*2^d+v)*b+j by ring,
        ih (by omega : 2*q < 2*c) h']
      congr 1
      rw [show 2^d*2-1-(2^d+v) = 2^d-1-v by omega]
      ring

end SquareBand.Gram
