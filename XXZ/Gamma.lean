module

public import XXZ.FreeFlow

/-!
# Nonnegative imaginary-time comparison kernel from signed ladder pulses
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper

open Matrix

variable {X : Type} [Fintype X] {ψ : Wave X} {A B C T : Op X}

def cov (ψ : Wave X) (T A B : Op X) := ev ψ A * ev ψ B - ev ψ (A*T*B)

theorem cov_add_left (ψ : Wave X) (T A B C : Op X) :
    cov ψ T (A+B) C = cov ψ T A C + cov ψ T B C := by
  simp only [cov,ev_add,add_mul]
  ring

theorem cov_add_right (ψ : Wave X) (T A B C : Op X) :
    cov ψ T A (B+C) = cov ψ T A B + cov ψ T A C := by
  simp only [cov,ev_add,mul_add]
  ring

theorem cov_smul (ψ : Wave X) (T A B : Op X) (a b : ℂ) :
    cov ψ T (a • A) (b • B) = a * b * cov ψ T A B := by
  simp only [cov,ev_smul,Matrix.mul_smul,Matrix.smul_mul]
  ring

theorem cov_flip (h : Flow ψ T) (A B : Op X) :
    conj (cov ψ T A B) = cov ψ T Bᴴ Aᴴ := by
  simp only [cov,map_sub,map_mul,← ev_adjoint,Matrix.conjTranspose_mul,h.symm.eq]
  rw [mul_assoc,mul_comm (ev ψ Aᴴ)]

theorem pulse_slope (x y : ℂ) (a b c : ℂ) :
    dx (fun x y => 1+x*a+y*b+x*y*c) x y = a+y*c ∧
    dy (fun x y => 1+x*a+y*b+x*y*c) x y = b+x*c := by
  constructor
  · simp only [dx]
    have hh := ((((hasDerivAt_id' x).mul_const a).const_add 1).add_const (y*b)).add
      (((hasDerivAt_id' x).mul_const y).mul_const c)
    simpa using! hh.deriv
  · simp only [dy]
    have hh := (((hasDerivAt_id' y).mul_const b).const_add (1+x*a)).add
      (((hasDerivAt_id' y).const_mul x).mul_const c)
    simpa using! hh.deriv

theorem cross_formula (a b c : ℂ) :
    Pair.cross (fun x y => 1+x*a+y*b+x*y*c) 0 = c-a*b := by
  have he : dy (fun x y => 1+x*a+y*b+x*y*c) = (fun x _ => b+x*c) :=
    funext fun x => funext fun y => (pulse_slope x y a b c).2
  rw [Pair.cross,he,(pulse_slope ..).1]
  simp [dx]

theorem polynomial_two (h : Law ψ) (ht : Flow ψ T) (A B : Op X) (x y : ℂ) :
    ev ψ (pulse A x * T * pulse B y) =
      1+x*ev ψ A+y*ev ψ B+x*y*ev ψ (A*T*B) := by
  have hh : ev ψ T = 1 := by simpa [ev_one,h.unit] using ht.left 1
  simp only [pulse,mul_add,add_mul,ev_add,mul_one,one_mul,Matrix.smul_mul,Matrix.mul_smul,
    ev_smul,ht.left,ht.right,hh]
  ring

theorem cov_nonneg (h : Law ψ) (hr : Plain ψ) (ht : Flow ψ T)
    (i j : X) (b c : Bool) : 0 ≤ (cov ψ T (signed i b) (signed j c)).re := by
  let A := signed i b
  let B := signed j c
  let M := fun x y => pulse A x * T * pulse B y
  have ha : Line 1 (pulse A) := by simpa [A] using ladder_line i b (show (0:ℝ) ≤ 1 by norm_num)
  have hb : Line 1 (pulse B) := by simpa [B] using ladder_line j c (show (0:ℝ) ≤ 1 by norm_num)
  have hx (y : ℂ) (hy : 0 ≤ y.im) : Line 1 (fun x => M x y) :=
    (ha.right ht.good).right (hb.good y hy)
  have hy (x : ℂ) (hx : 0 ≤ x.im) : Line 1 (M x) :=
    hb.left ((ha.good x hx).mul ht.good)
  have hh : ev ψ (M 0 0) = 1 := by simp [M,polynomial_two h ht]
  have hu : Pair 1 1 (fun x y => ev ψ (M x y)) := by
    refine ⟨fun y => ((ha.entries.right T).right (pulse B y)).ev ψ,
      fun x => (hb.entries.left (pulse A x * T)).ev ψ,h.two hx hy (hh.trans_ne one_ne_zero),?_,hh⟩
    intro x y
    exact (((fixed_one.add ((fixed_signed i b).smul (Complex.conj_ofReal x))).mul ht.real).mul
      (fixed_one.add ((fixed_signed j c).smul (Complex.conj_ofReal y)))).real hr
  have hv := hu.negative
  simp only [M,polynomial_two h ht,cross_formula,Complex.sub_re] at hv
  exact sub_nonneg.mpr (sub_nonpos.mp hv)

def corrY (ψ : Wave X) (T : Op X) (i j : X) : ℝ := (cov ψ T (skew i) (skew j)).re

theorem corrY_sum (ψ : Wave X) (T : Op X) (i j : X) :
    corrY ψ T i j = ∑ b, ∑ c, (cov ψ T (signed i b) (signed j c)).re := by
  simp only [corrY,skew,cov_add_left,cov_add_right,Complex.add_re,Fintype.sum_bool]
  ring

theorem corrY_nonneg (h : Law ψ) (hr : Plain ψ) (ht : Flow ψ T) (i j) :
    0 ≤ corrY ψ T i j := by
  rw [corrY_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => cov_nonneg h hr ht ..

theorem cov_le (h : Law ψ) (hr : Plain ψ) (ht : Flow ψ T) (i j b c) :
    ‖cov ψ T (signed i b) (signed j c)‖ ≤ corrY ψ T i j := by
  have hi := fixed_signed i b
  have hj := fixed_signed j c
  have hh : (cov ψ T (signed i b) (signed j c)).im = 0 := by
    rw [cov,Complex.sub_im,Complex.mul_im,hi.real hr,hj.real hr,
      ((hi.mul ht.real).mul hj).real hr]
    ring
  have he {z : ℂ} (hz : z.im = 0) : ‖z‖ = |z.re| := by
    have hm : z = (z.re:ℂ) := Complex.ext rfl hz
    conv => lhs; rw [hm,Complex.norm_real,Real.norm_eq_abs]
  rw [he hh,abs_of_nonneg (cov_nonneg h hr ht ..),corrY_sum]
  exact (Finset.single_le_sum (f := fun c => (cov ψ T (signed i b) (signed j c)).re)
    (fun _ _ => cov_nonneg h hr ht ..) (Finset.mem_univ c)).trans
    (Finset.single_le_sum (f := fun b => ∑ c, (cov ψ T (signed i b) (signed j c)).re)
      (fun _ _ => Finset.sum_nonneg fun _ _ => cov_nonneg h hr ht ..) (Finset.mem_univ b))

end XY.Square.Upper
