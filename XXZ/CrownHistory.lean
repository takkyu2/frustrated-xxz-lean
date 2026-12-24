module

public import XXZ.CrownChoice

/-!
# Positive sum over records and all compatible spin words
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crown

open Walls Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {σ τ : Config (Site L)} {e : Edge L}


variable {n : ℕ} [NeZero n]

abbrev Story (L n : ℕ) := Fin n → Letter L

abbrev Film (L n : ℕ) := Fin n → Config (Site L)

def Compatible (u : Story L n) (v : Film L n) : Prop :=
  ∀ i : Fin n, Allowed (u i) (v i) (v (i+1))

def price (t K δ : ℝ) (u : Story L n) := ∏ i, mass t K δ (u i)

omit [NeZero n] in
theorem price_pos (ht : 0 < t) (hk : 2*t < K) (hp : 0 < β) (u : Story L n) :
    0 < price t K β u := by
  apply prod_pos
  intro i _
  cases u i with
  | none => exact one_pos
  | some m => exact mul_pos hp (rate_pos ht hk m)

theorem film_eq (t K δ : ℝ) (v : Film L n) :
    ∏ i : Fin n, mesh t K δ L (v i) (v (i+1)) =
      ∑ u : Story L n, if Compatible u v then (price t K δ u:ℂ) else 0 := by
  simp_rw [mesh_entry]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : Compatible u v
  · rw [ite_eq_left h,price,Complex.ofReal_prod]
    exact prod_congr rfl fun i _ => ite_eq_left (h i)
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def gift (h β : ℝ) (v : Film L n) := Real.exp (β*h*particle (v 0))

def ink (h β : ℝ) (u : Story L n) :=
  ∑ v : Film L n, if Compatible u v then gift h β v else 0

theorem tiled_eq (t K h β : ℝ) (L : ℕ) :
    tiled t K h β L n =
      ∑ u : Story L n, price t K (Disk.dt n * β) u * ink h β u := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    have he := circle (mesh t K (Disk.dt (n+1) * β) L)
      (fun σ => (Real.exp (β*h*particle σ) : ℂ)) n
    simp only [film_eq,Finset.sum_mul,ite_mul,zero_mul] at he
    have hr := congrArg Complex.re he
    simp only [Complex.re_sum,apply_ite Complex.re,Complex.zero_re,← Complex.ofReal_mul,
      Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero] at hr
    unfold tiled
    rw [hr,sum_comm]
    simp only [ink,Finset.mul_sum,mul_ite,mul_zero,gift]

end XY.Square.Crown
