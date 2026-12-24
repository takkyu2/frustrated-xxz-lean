module

public import J1J2.Infrared
public import XXZ.StaticBound

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {X : Type} [Fintype X] {L : ℕ} {f : Cell → ℝ}
  {x : Cell} {p : Site L} {A B : ℝ}

/-- Real-valued Gram quadratic form evaluated on an indexed family of lattice sites (repetitions permitted). -/
def shape (f : Cell → ℝ) (i : X → Cell) (u : X → ℝ) :=
  ∑ a, ∑ b, u a * u b * f (i b - i a)

def Positive (f : Cell → ℝ) :=
  ∀ {I : Type} [Fintype I] (i : I → Cell) (u : I → ℝ), 0 ≤ shape f i u

theorem kernel_positive (h : Gram.IsKernel f) : Positive f := by
  intro I _ i u
  let s := univ.image i
  let a (x) : s := ⟨i x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  obtain ⟨m,U,hm,he⟩ := h s
  have hn := hm.square (∑ x, (u x : ℂ) • U (a x))
  simp only [Matrix.conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,sum_mul,mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    moment_sum,Complex.re_sum,moment_smul,Complex.re_ofReal_mul,he] at hn
  rw [sum_comm] at hn
  simp only [shape,mul_assoc]
  exact hn.trans_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem kernel_even (h : Gram.IsKernel f) (x : Cell) : f (-x) = f x := by
  let s := ({0,x} : Finset Cell)
  let a : s := ⟨0,by simp [s]⟩
  let b : s := ⟨x,by simp [s]⟩
  obtain ⟨m,U,hm,he⟩ := h s
  have hh := hm.adj ((U a)ᴴ * U b)
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at hh
  have hr := congrArg Complex.re hh
  rw [Complex.conj_re,he,he] at hr
  simpa only [a,b,zero_sub,sub_zero] using hr

/-- Finite-window Fejér structure factor defined purely from a correlation kernel without invoking a finite Hamiltonian. -/
def fejer (f : Cell → ℝ) (p : Site L) :=
  (∑ i, ∑ j, (tone p (j-i)).re * f (liftSite L j - liftSite L i)) / volume L

theorem fejer_form (f : Cell → ℝ) (p : Site L) :
    fejer f p * volume L = shape f (liftSite L) (fun i => (tone p i).re) +
      shape f (liftSite L) (fun i => (tone p i).im) := by
  rw [fejer,div_mul_cancel₀ _ (volume_pos L).ne']
  simp only [shape,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [tone_sub,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem fejer_pos (h : Positive f) (p : Site L) : 0 ≤ fejer f p := by
  apply nonneg_of_mul_nonneg_left _ (volume_pos L)
  rw [fejer_form]
  exact add_nonneg (h _ _) (h _ _)

/-- Lattice discrete Laplacian operator with Fourier symbol 1 − γ. -/
def laplace (f : Cell → ℝ) (x : Cell) := f x -
    (f (x+step false) + f (x-step false) + (f (x+step true) + f (x-step true)))/4

theorem laplace_even (he : ∀ x, f (-x) = f x) (x : Cell) :
    laplace f (-x) = laplace f x := by
  have h1 (a) : f (-x+a) = f (x-a) := by rw [← he,neg_add,neg_neg,sub_eq_add_neg]
  have h2 (a) : f (-x-a) = f (x+a) := by rw [← he,neg_sub]; simp [add_comm]
  simp only [laplace,he,h1,h2]
  ring

theorem laplace_positive (h : Positive f) : Positive (laplace f) := by
  intro I _ i u
  let v (x : I × Bool) := if x.2 then -u x.1 else u x.1
  let b (y : Cell) (x : I × Bool) := if x.2 then i x.1 + y else i x.1
  have hu (y : Cell) :
      shape f (b y) v = ∑ s, ∑ t, u s * u t *
        (2 * f (i t-i s) - f (i t-i s+y) - f (i t-i s-y)) := by
    simp only [shape,Fintype.sum_prod_type,Fintype.sum_bool,b,v,ite_true,
      Bool.false_eq_true,ite_false,← sum_add_distrib]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    rw [add_sub_add_right_eq_sub,show i t-(i s+y) = i t-i s-y by abel,
      show i t+y-i s = i t-i s+y by abel]
    ring
  have he : 4 * shape (laplace f) i u =
      shape f (b (step false)) v + shape f (b (step true)) v := by
    rw [hu,hu]
    simp only [shape,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    unfold laplace
    ring
  linarith only [he,h (b (step false)) v,h (b (step true)) v]

end FrustratedXXZ
