module

public import J1J2.MosaicReadout
public import J1J2.AntiPair

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {ω : State} {K t g : ℝ}


theorem toggle_single (i : Fin n) (σ : Spin n) :
    toggle (single i) σ = Function.update σ i (!(σ i)) := by
  funext j
  rw [toggle,unpack,Nat.testBit_xor,single_bit,Sector.bit]
  by_cases h : j = i
  · subst j
    rw [Function.update_self,decide_eq_true rfl]
    cases σ i <;> rfl
  rw [Function.update_of_ne h,decide_eq_false (show i.val ≠ j.val from fun t => h (Fin.ext t.symm))]
  cases σ j <;> rfl

def bitX (i : Fin n) := Mask.mk (single i) 0
def bitY (i : Fin n) := Mask.mk (single i) (single i)
def bitZ (i : Fin n) := Mask.mk 0 (single i)

theorem Mask.action (a : Mask) (h : a.x < 2^n) (ψ : Wave (Fin n)) (σ : Spin n) :
    (a.op n *ᵥ ψ) σ = (phaseAt a.z (toggle a.x σ):ℂ)*ψ (toggle a.x σ) := by
  have hx (j : Spin n) : (code σ ^^^ code j) = a.x ↔ j = toggle a.x σ := by
    rw [Nat.xor_comm]
    exact toggle_iff h
  rw [mulVec,dotProduct,Fintype.sum_eq_single (toggle a.x σ)]
  · simp only [op,Matrix.of_apply,Mask.entry,hx,ite_true]
  intro j hj
  simp [op,Mask.entry,hx,hj]

theorem x_op (i : Fin n) : (bitX i).op n = (2:ℂ) • spinX i := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [Mask.action _ (single_lt i)]
  simp only [bitX,phaseAt,Nat.zero_and,parity_zero,toggle_single,spinX,Matrix.smul_mulVec,
    Pi.smul_apply,smul_eq_mul,Matrix.add_mulVec,Pi.add_apply,ladder_apply]
  cases σ i <;> simp <;> congr 1 <;> funext t <;> by_cases h : t = i <;> simp [h]

theorem y_op (i : Fin n) : (bitY i).op n = (2:ℂ) • Instrument.skewY i := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [Mask.action _ (single_lt i)]
  simp only [bitY,phase_single,toggle_single,Function.update_self,Instrument.skewY,Matrix.smul_mulVec,
    Pi.smul_apply,smul_eq_mul,Matrix.sub_mulVec,Pi.sub_apply,ladder_apply]
  cases σ i <;> simp [Fold.sign] <;> congr 1 <;> funext t <;> by_cases h : t = i <;> simp [h]

theorem z_op (i : Fin n) : (bitZ i).op n = (-2:ℂ) • spinZ i := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [Mask.action _ (by change 0 < 2^n; positivity)]
  simp only [bitZ,phase_single,toggle,Nat.zero_xor,unpack_code,spinZ,Matrix.smul_mulVec,
    Pi.smul_apply,smul_eq_mul,Matrix.sub_mulVec,Pi.sub_apply,number_action,Matrix.one_mulVec]
  cases σ i <;> simp [Fold.sign]
  ring

def pairTag (i j : Fin n) := Mask.mk (single j) (single i ^^^ single j)

theorem bond_op (i j : Fin n) (h : i ≠ j) :
    (pairTag i j).op n = Auxiliary.bond i j := by
  have hh : single i &&& single j = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and,single_bit,Nat.zero_testBit]
    by_cases ht : i.val = k
    · simp [ht,show j.val ≠ k from fun e => h (Fin.ext (ht.trans e.symm))]
    simp [ht]
  have he := Mask.product (bitZ i) (bitY j) (single_lt j)
  rw [z_op,y_op] at he
  have hp : Mask.join (bitZ i) (bitY j) = pairTag i j := by
    simp [Mask.join,bitZ,bitY,pairTag]
  rw [hp,show Mask.factor (bitZ i) (bitY j) n = 1 by
    simp [Mask.factor,bitZ,bitY,hh,parity_zero],Int.cast_one,one_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul] at he
  rw [← he,Auxiliary.bond]
  norm_num

end Mosaic
end FrustratedXXZ
