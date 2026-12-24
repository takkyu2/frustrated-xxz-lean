module

public import XXZ.Pole

/-!
# Positive rational approximants to the complement of the zero-energy projection
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset

variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

variable {N : Form} {T : Average} {f g : Curve} {v : ℝ}


inductive Bank : Curve → Prop
  | single {v : ℝ} : 0 < v → Bank (pole v)
  | scale {f : Curve} : Bank f → ∀ a : ℝ, 0 ≤ a → Bank (a • f)
  | add {f g : Curve} : Bank f → Bank g → Bank (f+g)

theorem Bank.modest (h : Bank f) : Modest f := by
  induction h with
  | single hv => exact modest_pole hv
  | scale _ a _ hf => exact hf.scale _
  | add _ _ hf hg => exact hf.add hg

def jump (x : ℝ) := 2*x / (x^2+1)

theorem jump_bank : Bank jump := by
  have he : jump = (2:ℝ) • pole 1 := by
    funext x
    simp [jump,pole,mul_div_assoc]
  rw [he]
  exact (Bank.single zero_lt_one).scale _ (by norm_num)

theorem split_poles (hv : 0 < v) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a*b = 1 ∧ b-a = 2/v := by
  let u := Real.sqrt (1+v^2)
  have ht : u^2 = 1+v^2 := Real.sq_sqrt (by positivity)
  have hu : 1 < u := by
    have hh : 0 ≤ u := Real.sqrt_nonneg _
    nlinarith [sq_pos_of_pos hv]
  refine ⟨(u-1)/v,(u+1)/v,div_pos (by linarith) hv,by positivity,?_,?_⟩
  · field_simp
    linarith
  rw [← sub_div]
  ring

theorem jump_pole (hv : 0 < v) (ha : 0 < a) (hb : 0 < b)
    (he : a*b = 1) (hd : b-a = 2/v) (x : ℝ) :
    pole v (jump x) = 2/(v^2*(a+b)) * (a*pole a x + b*pole b x) := by
  have hu : v^2 * ((x^2+a^2)*(x^2+b^2)) = (2*x)^2+v^2*(x^2+1)^2 := by
    have hd' : (b-a)^2*v^2 = 4 := by rw [hd]; field_simp; ring
    have hh : a^2*b^2 = 1 := by rw [← mul_pow,he,one_pow]
    linear_combination x^2*hd' + v^2*hh + 2*v^2*x^2*he
  have hh : a*x*(x^2+b^2)+b*x*(x^2+a^2) = x*(a+b)*(x^2+1) := by
    linear_combination x*(a+b)*he
  unfold pole jump
  field_simp
  linear_combination x*(a+b)*(x^2+1)*hu - ((2*x)^2 + v^2*(x^2+1)^2)*hh

theorem Bank.jump (h : Bank f) : Bank (f ∘ jump) := by
  induction h with
  | single hv =>
    rename_i v
    obtain ⟨a,b,ha,hb,he,hd⟩ := split_poles hv
    have hh : pole v ∘ Spectral.jump =
        (2/(v^2*(a+b))) • (a • pole a + b • pole b) :=
      funext (jump_pole hv ha hb he hd)
    rw [hh]
    exact (((single ha).scale _ ha.le).add ((single hb).scale _ hb.le)).scale _ (by positivity)
  | scale _ a ha hf => exact hf.scale _ ha
  | add _ _ hf hg => exact hf.add hg

def high : ℕ → Curve
  | 0 => jump
  | n+1 => high n ∘ jump

theorem high_bank (n : ℕ) : Bank (high n) := by
  induction n with
  | zero => exact jump_bank
  | succ n ih => exact ih.jump

theorem high_succ (n : ℕ) (x : ℝ) : high (n+1) x = jump (high n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (jump x)

end XY.Square.Spectral
