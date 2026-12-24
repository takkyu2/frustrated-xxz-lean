module

public import J1J2.Correlations
public import XXZ.RebatePauli

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Auxiliary

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J] {ω : State} {f : X ↪ Cell}
  {i j k : X} {A B : Op X}

/-- Each oriented bond carries a real skew-adjoint Pauli word. -/
def bond (i j : X) : Op X := ((-4:ℝ):ℂ) • (spinZ i * Instrument.skewY j)

theorem bond_star (h : i ≠ j) : (bond i j)ᴴ = -bond i j := by
  have hx : (Instrument.skewY j)ᴴ = -Instrument.skewY j := by
    simp [Instrument.skewY,conjTranspose_smul,ladder_adj,← smul_neg]
  have hc := ad_zy i j
  rw [adOp,ite_eq_right h,sub_eq_zero] at hc
  rw [bond,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,conjTranspose_mul,
    spin_adjoint,hx,neg_mul,← hc,smul_neg]

theorem bond_unit (i j : X) : (bond i j)ᴴ * bond i j = 1 := by
  rw [bond,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,conjTranspose_mul,
    Matrix.smul_mul,Matrix.mul_smul,mul_assoc,← mul_assoc (spinZ i)ᴴ,half_z,
    Matrix.smul_mul,one_mul,Matrix.mul_smul,skew_square]
  norm_num [smul_smul]

def response (ω : State) (x y z : Cell) :=
  (if x = y then -4 * yPair ω (z-y) else 0) + (if x = z then 4 * zPair ω (z-y) else 0)

theorem commutator (hw : TI ω) (f : X ↪ Cell) (k i j : X) :
    readout ω f (adOp (spinX k) (bond i j)) = response ω (f k) (f i) (f j) := by
  have hy := read_y hw f i j
  have hz := read_z hw f i j
  have neg (a : Op X) : moment (pull f ω) (-a) = -moment (pull f ω) a := by
    rw [← neg_one_smul ℂ a,moment_smul,neg_one_mul]
  unfold readout at hy hz ⊢
  rw [bond,ad_smul,ad_product,ad_xz,ad_xy, response]
  simp only [moment_smul,Complex.re_ofReal_mul,moment_add,Complex.add_re,f.injective.eq_iff]
  have h0 : moment (pull f ω) 0 = 0 := by
    simpa only [zero_smul,zero_mul] using moment_smul (pull f ω) 0 (1 : Op X)
  split_ifs <;>
    simp only [zero_mul,mul_zero,neg_mul,mul_neg,neg,Complex.neg_re,hy,hz,h0,Complex.zero_re] <;>
    ring

theorem complete (hw : TI ω) (f : X ↪ Cell) (ha : Aᴴ = A) (hb : Bᴴ = -B) :
    readout ω f (adOp A B) ≤ readout ω f (A*A) + readout ω f (Bᴴ*B) := by
  have ht := (hw.1.valid.rep f).square (A-B)
  rw [conjTranspose_sub,ha,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hb,neg_mul,neg_mul] at ht
  have neg (a : Op X) : moment (pull f ω) (-a) = -moment (pull f ω) a := by
    rw [← neg_one_smul ℂ a,moment_smul,neg_one_mul]
  simp only [readout,adOp,hb,neg_mul,moment_sub,Complex.sub_re,neg,Complex.neg_re] at ht ⊢
  linarith only [ht]

def sumOp (a : I → ℝ) (P : I → Op X) := ∑ s, (a s : ℂ) • P s

def covariance (ω : State) (f : X ↪ Cell) (l r : J → X) (b : J → ℝ) :=
  ∑ i, ∑ j, b i * b j * readout ω f ((bond (l i) (r i))ᴴ * bond (l j) (r j))

def coupling (ω : State) (x : I → Cell) (l r : J → Cell) (a : I → ℝ) (b : J → ℝ) :=
  ∑ i, ∑ j, a i * b j * response ω (x i) (l j) (r j)

theorem variance (ω : State) (f : X ↪ Cell) (a : I → ℝ) (P : I → Op X) :
    readout ω f ((sumOp a P)ᴴ * sumOp a P) =
      ∑ i, ∑ j, a i * a j * readout ω f ((P i)ᴴ * P j) := by
  simp only [sumOp,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    readout,moment_sum,Complex.re_sum,moment_smul,Complex.re_ofReal_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

/-- The commutator term is evaluated on two sites even for long packets.
This estimate uses only positivity of the state and translation invariance. -/
theorem packet (hw : TI ω) (f : X ↪ Cell) (x : I → X) (l r : J → X) (hn : ∀ j, l j ≠ r j)
    (a : I → ℝ) (b : J → ℝ) :
    coupling ω (f ∘ x) (f ∘ l) (f ∘ r) a b - covariance ω f l r b ≤
      shape (transverseKernel ω) (f ∘ x) a := by
  let P := fun i => spinX (x i)
  let Q := fun j => bond (l j) (r j)
  have ha : (sumOp a P)ᴴ = sumOp a P := by
    simp only [sumOp,P,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
      Complex.conj_ofReal,Instrument.x_adj]
  have hb : (sumOp b Q)ᴴ = -sumOp b Q := by
    simp only [sumOp,Q,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
      Complex.conj_ofReal,fun j => bond_star (hn j),smul_neg,sum_neg_distrib]
  have hc := complete hw f ha hb
  have hh := variance ω f a P
  rw [ha] at hh
  rw [hh,variance] at hc
  have hx : readout ω f (adOp (sumOp a P) (sumOp b Q)) =
      coupling ω (f ∘ x) (f ∘ l) (f ∘ r) a b := by
    simp only [sumOp,P,Q,coupling,sum_ad,smul_ad,ad_sum,ad_smul,Finset.smul_sum,
      Function.comp_apply,← commutator hw f]
    simp only [readout,moment_sum,Complex.re_sum,moment_smul,Complex.re_ofReal_mul,
      mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hx] at hc
  simp only [P,Instrument.x_adj,x_kernel hw] at hc
  exact sub_le_iff_le_add.mpr hc

end Auxiliary
end FrustratedXXZ
