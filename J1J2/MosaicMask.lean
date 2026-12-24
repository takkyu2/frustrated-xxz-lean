module

public import J1J2.MosaicCharacter

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}


def toggle (x : ℕ) (σ : Spin n) : Spin n := unpack n (x ^^^ code σ)

theorem toggle_code (h : i < 2^n) (σ : Spin n) : code (toggle i σ) = i ^^^ code σ :=
  code_unpack (Nat.xor_lt_two_pow h (code_lt σ))

theorem toggle_iff (h : i < 2^n) :
    (code σ ^^^ code τ) = i ↔ σ = toggle i τ := by
  constructor
  · intro he
    apply Sector.injective
    rw [toggle_code h,← he,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  intro he
  rw [he,toggle_code h,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem toggle_phase (h : i < 2^n) (z : ℕ) (σ : Spin n) :
    phaseAt z (toggle i σ) = parity (z &&& i) n * phaseAt z σ := by
  rw [phaseAt,toggle_code h,Nat.and_xor_distrib_left,parity_xor,phaseAt]

structure Mask where
  x : ℕ
  z : ℕ
deriving DecidableEq

namespace Mask

variable (a b : Mask)

def admissible (a : Mask) (n : ℕ) :=
  (a.x < 2^n ∧ a.z < 2^n) ∧ parity (a.z &&& a.x) n = 1 ∧ parity a.z n = 1

def entry (a : Mask) (σ τ : Spin n) : ℤ :=
  if (code σ ^^^ code τ) = a.x then phaseAt a.z τ else 0

def op (a : Mask) (n : ℕ) : Op (Fin n) :=
  Matrix.of fun σ τ => (a.entry σ τ:ℂ)

def join := Mask.mk (a.x ^^^ b.x) (a.z ^^^ b.z)
def factor (n : ℕ) := parity (a.z &&& b.x) n

theorem product (hb : b.x < 2^n) :
    a.op n * b.op n = ((a.factor b n:ℤ):ℂ) • (a.join b).op n := by
  ext σ τ : 1
  rw [Matrix.mul_apply,Fintype.sum_eq_single (toggle b.x τ)]
  · have eq : (code σ ^^^ code (toggle b.x τ)) = a.x ↔
        (code σ ^^^ code τ) = a.x ^^^ b.x := by
      rw [toggle_code hb,Nat.xor_comm b.x,← Nat.xor_assoc]
      constructor
      · intro h
        rw [← h,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
      intro h
      rw [h,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    rw [Matrix.smul_apply,smul_eq_mul]
    simp only [op,Matrix.of_apply,entry,join,eq,toggle_iff hb,ite_true,toggle_phase hb,
      phase_xor,factor,Int.cast_mul,Int.cast_ite,Int.cast_zero]
    split <;> ring
  intro k hk
  simp [op,entry,toggle_iff hb,hk]

theorem reversed (h : a.admissible n) (σ τ : Spin n) :
    a.entry σ τ = a.entry τ σ := by
  rw [entry,entry,Nat.xor_comm (code τ)]
  split
  · next he =>
      rw [(toggle_iff h.1.1).mp he,toggle_phase h.1.1,h.2.1,one_mul]
  rfl

theorem inverted (h : a.admissible n) (σ τ : Spin n) :
    a.entry (turn σ) (turn τ) = a.entry σ τ := by
  have he : (code (turn σ) ^^^ code (turn τ)) = (code σ ^^^ code τ) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_xor]
    by_cases hk : k < n
    · let t : Fin n := ⟨k,hk⟩
      change ((code (turn σ)).testBit t.val ^^ (code (turn τ)).testBit t.val) =
        ((code σ).testBit t.val ^^ (code τ).testBit t.val)
      simp only [Sector.bit,Fold.turn]
      cases σ t <;> cases τ t <;> decide
    have ht := le_of_not_gt hk
    simp only [code_bit _ k ht]
  rw [entry,entry,he,phase_turn,h.2.2,one_mul]

def image (p : Mirror n) := Mask.mk (mapBits p a.x) (mapBits p a.z)

theorem reflected (p : Mirror n) (h : a.admissible n) (σ τ : Spin n) :
    a.entry (p.perm σ) (p.perm τ) = (a.image p).entry σ τ := by
  have he : mapBits p (code σ ^^^ code τ) = a.x ↔ (code σ ^^^ code τ) = mapBits p a.x := by
    constructor
    · intro t
      rw [← t,map_back p (xor_lt _ _)]
    intro t
    rw [t,map_back p h.1.1]
  rw [entry,entry,← map_code,← map_code,← map_xor,phase_perm]
  exact if_congr he rfl rfl

end Mask

end Mosaic
end FrustratedXXZ
