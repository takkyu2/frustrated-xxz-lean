module

public import J1J2.Fejer

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {X : Type} [Fintype X] {L : ℕ} {f : Cell → ℝ}
  {x : Cell} {p : Site L} {A B : ℝ}


/-- The square lattice random walk is the multiplier γ. -/
def drift (f : Cell → ℝ) (x : Cell) :=
    (f (x+step false) + f (x-step false) + (f (x+step true) + f (x-step true)))/4

def walk (f : Cell → ℝ) : ℕ → Cell → ℝ
  | 0 => f
  | n+1 => drift (walk f n)

theorem walk_continuous (n : ℕ) (x : Cell) : Continuous (fun f => walk f n x) := by
  induction n generalizing x with
  | zero => simp only [walk]; exact continuous_apply _
  | succ n ih =>
    simp only [walk,drift]
    exact (((ih _).add (ih _)).add ((ih _).add (ih _))).div_const _

theorem walk_laplace (f : Cell → ℝ) (n : ℕ) (x : Cell) :
    walk (laplace f) n x = walk f n x - walk f (n+1) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change drift (walk (laplace f) n) x = drift (walk f n) x - drift (walk f (n+1)) x
    simp only [drift,ih]
    ring

theorem walk_one (he : ∀ x, f (-x) = f x) : walk f 1 0 = near f := by
  simp only [walk,drift,near,zero_add,zero_sub,he]
  ring

theorem spectral_walk (he : ∀ x, f (-x) = f x) (L n : ℕ) (x : Cell) :
    ∑ p : Site L, (tone p (project L x)).re * (gamma p ^ n * fejer f p) =
      volume L * walk (localAverage L f) n x := by
  induction n generalizing x with
  | zero => simpa only [pow_zero,one_mul,walk] using fejer_words he L x
  | succ n ih =>
    have hx (p : Site L) (a) : (tone p (project L x)).re * cosP p a =
        ((tone p (project L (x-step a))).re + (tone p (project L (x+step a))).re)/2 := by
      rw [cosP,cos_mul,project_add,show project L (x-step a) =
        project L x - project L (step a) by simp [project]]
    rw [walk,drift,← mul_div_assoc,mul_add,mul_add,mul_add,← ih,← ih,← ih,← ih,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun p _ => ?_
    rw [pow_succ',← mul_assoc,← mul_assoc]
    conv_lhs => arg 1; arg 1; arg 2; rw [gamma]
    rw [← mul_div_assoc,mul_add,hx,hx]
    ring

theorem spectral_origin (he : ∀ x, f (-x) = f x) (L n : ℕ) :
    ∑ p : Site L, gamma p ^ n * fejer f p =
      volume L * walk (localAverage L f) n 0 := by
  simpa only [show project L 0 = 0 by simp [project],tone_zero,Complex.one_re,one_mul]
    using spectral_walk he L n 0

theorem spectral_window (he : ∀ x, f (-x) = f x) (L : ℕ) (F : Finset Cell) :
    ∑ p : Site L, test F p * fejer f p = volume L * Gram.square (localAverage L f) F := by
  simp only [Momentum.test,Gram.square,Gram.cross,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  simp only [mul_div_assoc',mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by rw [sum_comm]; simp only [fejer_words he]

end FrustratedXXZ
