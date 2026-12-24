module

public import J1J2.MosaicSignal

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


open Diamond Stencil TorusFee TorusFee.Harmonic Auxiliary

variable {w r : ℕ}


def scalarTag := Mask.mk 0 0

def Rod.xx (x : Rod) := (bitX x.src).join (bitX x.dst)
def Rod.zz (x : Rod) := (bitZ x.src).join (bitZ x.dst)
def Rod.yy (x : Rod) := (bitY x.src).join (bitY x.dst)
def Rod.bin (x : Rod) := label x.src x.dst

theorem scalar_op (n : ℕ) : scalarTag.op n = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [Mask.action _ (by change 0 < 2^n; positivity)]
  simp [scalarTag,toggle,unpack_code,phaseAt,parity_zero]

theorem scalar_signal (hw : TI ω) : signal ω scalarTag = 1 := by
  have hh (θ : Fin 8) : moment (pull (place θ) ω) 1 = 1 := by
    rw [← wordOp_nil,(hw.1.valid.rep (place θ)).word,pull_apply,ensemble_empty (hw.1 Node (place θ))]
  norm_num [signal,scalar_op,hh]

theorem Rod.opx (x : Rod) : x.xx.op 13 = (4:ℂ) • (spinX x.src * spinX x.dst) := by
  have he := Mask.product (bitX x.src) (bitX x.dst) (single_lt _)
  rw [x_op,x_op,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at he
  have h1 : (bitX x.src).factor (bitX x.dst) 13 = 1 := by
    simp [bitX,Mask.factor,parity_zero]
  norm_num [Rod.xx,h1] at he ⊢
  exact he.symm

theorem Rod.opz (x : Rod) : x.zz.op 13 = (4:ℂ) • (spinZ x.src * spinZ x.dst) := by
  have he := Mask.product (bitZ x.src) (bitZ x.dst) (n:=13)
    (by change 0 < 2^13; decide)
  rw [z_op,z_op,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at he
  have h1 : (bitZ x.src).factor (bitZ x.dst) 13 = 1 := by
    simp [bitZ,Mask.factor,parity_zero]
  norm_num [Rod.zz,h1] at he ⊢
  exact he.symm

theorem x_signal (hw : TI ω) (x : Rod) :
    signal ω x.xx = 4 * average (transverseKernel ω) x.bin := by
  have he (θ : Fin 8) :
      (moment (pull (place θ) ω) (x.xx.op 13)).re =
      4 * transverseKernel ω (place θ x.dst-place θ x.src) := by
    rw [x.opx,moment_smul,← x_kernel hw]
    norm_num [readout,Complex.mul_re]
  simp only [signal,he,← Finset.mul_sum,Diamond.reduce x.ne,Rod.bin]
  ring

theorem z_signal (hw : TI ω) (x : Rod) :
    signal ω x.zz = 4 * average (zPair ω) x.bin := by
  have he (θ : Fin 8) :
      (moment (pull (place θ) ω) (x.zz.op 13)).re =
      4 * zPair ω (place θ x.dst-place θ x.src) := by
    rw [x.opz,moment_smul,← read_z hw]
    norm_num [readout,Complex.mul_re]
  simp only [signal,he,← Finset.mul_sum,Diamond.reduce x.ne,Rod.bin]
  ring

theorem Rod.opy (x : Rod) : x.yy.op 13 =
    (4:ℂ) • (Instrument.skewY x.src * Instrument.skewY x.dst) := by
  have hh : single x.src &&& single x.dst = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and,single_bit,Nat.zero_testBit]
    by_cases ht : x.src.val = k
    · simp [ht,show x.dst.val ≠ k from fun e => x.ne (Fin.ext (ht.trans e.symm))]
    simp [ht]
  have he := Mask.product (bitY x.src) (bitY x.dst) (single_lt _)
  rw [y_op,y_op,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at he
  have h1 : (bitY x.src).factor (bitY x.dst) 13 = 1 := by
    simp [bitY,Mask.factor,hh,parity_zero]
  norm_num [Rod.yy,h1] at he ⊢
  exact he.symm

theorem y_signal (hw : TI ω) (hb : Balanced ω) (x : Rod) :
    signal ω x.yy = -signal ω x.xx := by
  have he (θ : Fin 8) :
      (moment (pull (place θ) ω) (x.yy.op 13)).re =
      (-4) * transverseKernel ω (place θ x.dst-place θ x.src) := by
    have hn : 0 ≠ place θ x.dst-place θ x.src :=
      (sub_ne_zero.mpr ((place θ).injective.ne x.ne.symm)).symm
    have ht := read_y hw (place θ) x.src x.dst
    rw [(hb _ hn).2,← (hb _ hn).1] at ht
    rw [x.opy,moment_smul]
    norm_num [readout,Complex.mul_re] at ht ⊢
    linarith only [ht]
  rw [x_signal hw]
  simp only [signal,he,← Finset.mul_sum,Diamond.reduce x.ne,Rod.bin]
  ring

end Mosaic
end FrustratedXXZ
