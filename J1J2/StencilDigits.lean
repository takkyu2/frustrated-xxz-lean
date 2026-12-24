module

public import J1J2.HarmonicCharge

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Stencil

open TorusFee TorusFee.Harmonic

variable {r n m w : ℕ} {B t : ℤ}

/-- A finite signed-digit expansion in a base strictly exceeding the coefficient bound vanishes
iff every coefficient vanishes, without requiring nonnegativity or canonical rounding. -/
theorem vanish (f : Fin n → ℤ) (hb : 0 < B)
    (hs : ∑ i, f i * B^i.val = 0) (hd : ∀ i, |f i| < B) : ∀ i, f i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n h =>
    rw [Fin.sum_univ_succ] at hs
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,← mul_assoc,
      ← Finset.sum_mul] at hs
    have h0 : f 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=B)
      · exact ⟨-(∑ i : Fin n, f i.succ * B^i.val), by linarith⟩
      have he := hd 0
      rwa [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos hb]
    rw [h0,zero_add] at hs
    have hu := h (fun i => f i.succ) ((mul_eq_zero.mp hs).resolve_right hb.ne')
      (fun i => hd i.succ)
    exact Fin.cases h0 hu

theorem compare (f g : Fin n → ℤ) (hb : 0 < B)
    (hs : ∑ i, f i * B^i.val = ∑ i, g i * B^i.val)
    (hd : ∀ i, |f i - g i| < B) : f = g := by
  have hh : ∑ i, (f i-g i)*B^i.val = 0 := by
    simp only [sub_mul,sum_sub_distrib,hs,sub_self]
  exact funext fun i => sub_eq_zero.mp (vanish (fun j => f j-g j) hb hh hd i)

variable {I : Type} [Fintype I] {pos : I → Fin m} {a : I → ℤ}

def collect (a : I → ℤ) (pos : I → Fin m) (j : Fin m) :=
  ∑ i, if pos i = j then a i else 0

theorem pair (a : I → ℤ) (pos : I → Fin m) (f : Fin m → ℤ) :
    ∑ i, a i * f (pos i) = ∑ j, collect a pos j * f j := by
  simp only [collect,Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:= (univ : Finset (Fin m)))]
  simp

theorem pair_real (a : I → ℤ) (pos : I → Fin m) (f : Fin m → ℝ) :
    ∑ i, (a i : ℝ) * f (pos i) = ∑ j, (collect a pos j : ℝ) * f j := by
  simp only [collect,Int.cast_sum,Int.cast_ite,Int.cast_zero,Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:= (univ : Finset (Fin m)))]
  simp

theorem collect_le (h : ∀ i, |a i| ≤ t) (pos : I → Fin m) (j : Fin m) :
    |collect a pos j| ≤ Fintype.card I * t := by
  have ht : |collect a pos j| ≤ ∑ _ : I, t := by
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i _
    split
    · exact h i
    rw [abs_zero]
    exact (abs_nonneg _).trans (h i)
  simpa using ht

theorem verify (f : Fin m → ℤ) (hb : 0 < B)
    (ha : ∀ i, |a i| ≤ t) (hf : ∀ j, |f j| + Fintype.card I * t < B)
    (hs : ∑ i, a i * B^(pos i).val = ∑ j, f j * B^j.val) :
    collect a pos = f := by
  apply compare _ _ hb
  · exact (pair a pos (fun j => B^j.val)).symm.trans hs
  intro j
  rw [abs_sub_comm]
  exact lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add le_rfl (collect_le ha pos j))) (hf j)

def foldZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => foldZ f n + f n

theorem fold_sum (f : ℕ → ℤ) (n : ℕ) :
    foldZ f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [foldZ]
  | succ n h =>
    rw [foldZ,Fin.sum_univ_castSucc,h]
    rfl

def shiftedZ (a : ℤ) (k : ℕ) : ℤ :=
  bif a < 0 then -Int.ofNat (Nat.shiftLeft a.natAbs k)
    else Int.ofNat (Nat.shiftLeft a.natAbs k)

theorem shifted_eq (a : ℤ) (k : ℕ) : shiftedZ a k = a*2^k := by
  have he : Nat.shiftLeft a.natAbs k = a.natAbs * 2^k := Nat.shiftLeft_eq _ _
  simp only [shiftedZ,Bool.cond_eq_ite,decide_eq_true_eq,he,Int.ofNat_eq_natCast]
  push_cast
  split
  next h => rw [abs_of_neg h]; ring
  next h => rw [abs_of_nonneg (le_of_not_gt h)]

def put (width : ℕ) (p : ℕ → ℕ) (a : ℕ → ℤ) :=
  foldZ (fun i => shiftedZ (a i) (width * p i))

theorem put_eq (width : ℕ) (p : ℕ → ℕ) (a : ℕ → ℤ) (n : ℕ) :
    put width p a n = ∑ i : Fin n, a i.val * ((2:ℤ)^width)^(p i.val) := by
  simp only [put,fold_sum,shifted_eq,pow_mul]

end Stencil
end FrustratedXXZ
