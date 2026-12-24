module

public import J1J2.SectorBound

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Sector

open Diag

variable {n : ℕ} {X : Type} [Fintype X] {m : Table X}

abbrev Spin (n : ℕ) := Config (Fin n)

/-- Binary integer encoding of an n-site spin configuration, padding unused higher bits with false. -/
def code (σ : Spin n) := Price.pack (fun i => if h : i<n then σ ⟨i,h⟩ else false) n

theorem bit (σ : Spin n) (i : Fin n) : (code σ).testBit i.val = σ i := by
  simp [code,Price.pack_bit,i.isLt]

theorem injective : Function.Injective (code (n:=n)) := by
  intro σ τ he
  funext i
  rw [← bit σ i,he,bit]

theorem bound_of_bits {k : ℕ} (h : ∀ i, n ≤ i → k.testBit i = false) : k < 2^n := by
  have ht : k ≤ 2^n-1 := by
    apply Nat.le_of_testBit
    intro i hi
    have he : i < n := lt_of_not_ge fun hr => by rw [h i hr] at hi; contradiction
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true he]
  have : 0 < (2:ℕ)^n := by positivity
  omega

theorem code_bit (σ : Spin n) (i : ℕ) (hi : n ≤ i) : (code σ).testBit i = false := by
  simp [code,Price.pack_bit,not_lt.mpr hi]

theorem code_lt (σ : Spin n) : code σ < 2^n := bound_of_bits (code_bit σ)

theorem xor_lt (σ τ : Spin n) : (code σ ^^^ code τ) < 2^n := by
  apply bound_of_bits
  intro i hi
  rw [Nat.testBit_xor,code_bit σ i hi,code_bit τ i hi]
  decide

def mask (x y : Fin n) : ℕ := (1 <<< x.val) ^^^ (1 <<< y.val)

theorem mask_bit (x y : Fin n) (i : ℕ) :
    (mask x y).testBit i = (decide (x.val = i) ^^ decide (y.val = i)) := by
  simp only [mask,Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]

theorem flip_code {σ : Spin n} {x y : Fin n} (hd : σ x ≠ σ y) :
    (code σ ^^^ mask x y) = code (Diag.flip x y σ) := by
  have hn : x ≠ y := fun h => hd (congrArg σ h)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,mask_bit]
  by_cases hi : i < n
  · let a : Fin n := ⟨i,hi⟩
    change ((code σ).testBit a.val ^^ (decide (x.val=a.val) ^^ decide (y.val=a.val))) =
      (code (Diag.flip x y σ)).testBit a.val
    rw [bit,bit]
    change (σ a ^^ (decide (x.val=a.val) ^^ decide (y.val=a.val))) = σ (Equiv.swap x y a)
    by_cases h1 : a = x
    · rw [h1,Equiv.swap_apply_left]
      simp [show y.val ≠ x.val from fun he => hn (Fin.ext he.symm)]
      revert hd; cases σ x <;> cases σ y <;> simp
    by_cases h2 : a = y
    · rw [h2,Equiv.swap_apply_right]
      simp [show x.val ≠ y.val from fun he => hn (Fin.ext he)]
      revert hd; cases σ x <;> cases σ y <;> simp
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp [show x.val ≠ a.val from fun he => h1 (Fin.ext he.symm),
      show y.val ≠ a.val from fun he => h2 (Fin.ext he.symm)]
  have hg := le_of_not_gt hi
  simp [code_bit _ i hg,show x.val ≠ i by omega,show y.val ≠ i by omega]

theorem flip_iff {σ τ : Spin n} {x y : Fin n} (hd : σ x ≠ σ y) :
    (code σ ^^^ code τ) = mask x y ↔ τ = Diag.flip x y σ := by
  rw [← injective.eq_iff (a:=τ),← flip_code hd]
  constructor
  · intro h
    rw [← h,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  intro h
  rw [h,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

def active (k t : ℕ) := (!(k &&& t == 0)) && (!(k &&& t == t))

theorem touches {x y : Fin n} (he : x ≠ y) (σ : Spin n) :
    active (code σ) (mask x y) = true ↔ σ x ≠ σ y := by
  have hyx : y.val ≠ x.val := fun h => he (Fin.ext h.symm)
  have hx : (mask x y).testBit x.val = true := by simp [mask_bit,hyx]
  have hy : (mask x y).testBit y.val = true := by simp [mask_bit,Ne.symm hyx]
  have hp (i : ℕ) (hi : i ≠ x.val) (hj : i ≠ y.val) :
      (mask x y).testBit i = false := by simp [mask_bit,Ne.symm hi,Ne.symm hj]
  simp only [active,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne]
  constructor
  · rintro ⟨h0,h1⟩ h
    cases hd : σ x with
    | false =>
      apply h0
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases ha : i=x.val
      · simp [ha,Nat.testBit_and,bit,hd]
      by_cases hb : i=y.val
      · simp [hb,Nat.testBit_and,bit,← h,hd]
      simp [Nat.testBit_and,hp i ha hb]
    | true =>
      apply h1
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases ha : i=x.val
      · simp [ha,Nat.testBit_and,bit,hd]
      by_cases hb : i=y.val
      · simp [hb,Nat.testBit_and,bit,← h,hd]
      simp [Nat.testBit_and,hp i ha hb]
  intro hn
  constructor <;> intro h
  · have ha := congrArg (fun k : ℕ => k.testBit x.val) h
    have hb := congrArg (fun k : ℕ => k.testBit y.val) h
    simp [Nat.testBit_and,bit,hx,hy] at ha hb
    exact hn (ha.trans hb.symm)
  have ha := congrArg (fun k : ℕ => k.testBit x.val) h
  have hb := congrArg (fun k : ℕ => k.testBit y.val) h
  simp [Nat.testBit_and,bit,hx,hy] at ha hb
  exact hn (ha.trans hb.symm)

end Sector
end FrustratedXXZ
