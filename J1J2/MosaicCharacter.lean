module

public import J1J2.MosaicCheck

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}


/-- Parity sign equal to the product of the Pauli-Z eigenvalues over the sites selected by a bit mask. -/
def parity (x : ℕ) : ℕ → ℤ
  | 0 => 1
  | n+1 => parity x n * Fold.sign (x.testBit n)

theorem parity_prod (x n : ℕ) :
    parity x n = ∏ i : Fin n, Fold.sign (x.testBit i.val) := by
  induction n with
  | zero => simp [parity]
  | succ n h =>
    rw [parity,Fin.prod_univ_castSucc,h]
    rfl

theorem parity_xor (x y n : ℕ) :
    parity (x ^^^ y) n = parity x n * parity y n := by
  simp only [parity_prod,← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  cases x.testBit i.val <;> cases y.testBit i.val <;> decide

theorem parity_zero (n : ℕ) : parity 0 n = 1 := by simp [parity_prod,Fold.sign]

theorem parity_sq (x n : ℕ) : parity x n * parity x n = 1 := by
  rw [← parity_xor,Nat.xor_self,parity_zero]

def phaseAt (z : ℕ) (σ : Spin n) := parity (z &&& code σ) n

theorem phase_prod (z : ℕ) (σ : Spin n) :
    phaseAt z σ = ∏ i : Fin n, Fold.sign (z.testBit i.val && σ i) := by
  simp only [phaseAt,parity_prod,Nat.testBit_and,Sector.bit]

theorem phase_xor (x y : ℕ) (σ : Spin n) :
    phaseAt (x ^^^ y) σ = phaseAt x σ * phaseAt y σ := by
  simp only [phaseAt, Nat.and_comm _ (code σ),Nat.and_xor_distrib_left,parity_xor]

theorem phase_turn (z : ℕ) (σ : Spin n) :
    phaseAt z (turn σ) = parity z n * phaseAt z σ := by
  simp only [phase_prod,parity_prod,← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold Fold.turn
  cases z.testBit i.val <;> cases σ i <;> decide

def single (i : Fin n) := 1 <<< i.val

theorem single_bit (i : Fin n) (j : ℕ) : (single i).testBit j = decide (i.val = j) := by
  simp only [single,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]

theorem single_lt (i : Fin n) : single i < 2^n := by
  apply bound_of_bits
  intro j hj
  rw [single_bit,decide_eq_false (by omega : i.val ≠ j)]

theorem phase_single (i : Fin n) (σ : Spin n) :
    phaseAt (single i) σ = Fold.sign (σ i) := by
  rw [phase_prod,Fintype.prod_eq_single i]
  · simp [single_bit]
  intro j hj
  simp [single_bit,show i.val ≠ j.val from fun h => hj (Fin.ext h.symm),Fold.sign]

theorem code_unpack (h : i < 2^n) : code (unpack n i) = i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · exact Sector.bit (unpack n i) ⟨j,hj⟩
  have hn : n ≤ j := le_of_not_gt hj
  rw [code_bit _ _ hn,Nat.testBit_eq_false_of_lt (h.trans_le
    (Nat.pow_le_pow_right (by norm_num) hn))]

def mapBits (p : Mirror n) (i : ℕ) := code (p.perm (unpack n i))

theorem bit_map (p : Mirror n) (i : ℕ) (k : Fin n) :
    (mapBits p i).testBit k.val = i.testBit (p.act k).val := Sector.bit _ k

theorem map_code (p : Mirror n) (σ : Spin n) : mapBits p (code σ) = code (p.perm σ) := by
  rw [mapBits,unpack_code]

theorem map_back (p : Mirror n) (h : i < 2^n) : mapBits p (mapBits p i) = i := by
  rw [mapBits,mapBits,unpack_code,p.invol _,code_unpack h]

theorem map_xor (p : Mirror n) (i j : ℕ) :
    mapBits p (i ^^^ j) = mapBits p i ^^^ mapBits p j := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  by_cases hk : k < n
  · let b : Fin n := ⟨k,hk⟩
    change (mapBits p (i ^^^ j)).testBit b.val = _
    rw [bit_map,Nat.testBit_xor,← bit_map p i,← bit_map p j]
  have ht := le_of_not_gt hk
  simp only [mapBits,code_bit _ k ht]
  decide

theorem phase_perm (p : Mirror n) (z : ℕ) (σ : Spin n) :
    phaseAt z (p.perm σ) = phaseAt (mapBits p z) σ := by
  rw [phase_prod,phase_prod]
  let e : Fin n ≃ Fin n := ⟨p.act,p.act,p.inv,p.inv⟩
  rw [← Equiv.prod_comp e (fun i : Fin n => Fold.sign ((mapBits p z).testBit i.val && σ i))]
  refine prod_congr rfl fun i _ => ?_
  change _ = Fold.sign ((mapBits p z).testBit (p.act i).val && σ (p.act i))
  rw [bit_map,p.inv i]
  rfl

end Mosaic
end FrustratedXXZ
