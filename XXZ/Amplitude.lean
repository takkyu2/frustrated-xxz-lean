module

public import XXZ.BondCone

/-!
# Matrix elements with all spectator sites factored out
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

open Finset

variable {X : Type} [Fintype X]

def amp (A : Op X) (x y : X → ℂ) := symbol (changeBasis A) x y

theorem amp_add (A B : Op X) (x y : X → ℂ) :
    amp (A+B) x y = amp A x y + amp B x y := by
  simp [amp,basis_add,symbol,add_mul,sum_add_distrib]

theorem amp_sub (A B : Op X) (x y : X → ℂ) :
    amp (A-B) x y = amp A x y - amp B x y := by
  simp [amp,basis_sub,symbol,sub_mul,sum_sub_distrib]

theorem amp_smul (c : ℂ) (A : Op X) (x y : X → ℂ) :
    amp (c • A) x y = c * amp A x y := by
  simp [amp,basis_smul,symbol,mul_sum,mul_assoc]

theorem amp_unit (x y : X → ℂ) :
    amp 1 x y = ∏ i, (1 + x i * y i) := by
  rw [amp,basis_one,← diag_one,diag_symbol]; simp

theorem local_number (i : X) : tensor (put i (unit true true)) = hop i i := by
  have h : unit true false * unit false true = unit true true := by
    ext a b
    cases a <;> cases b <;> simp [unit,Matrix.mul_apply]
  rw [hop,← local_ladder,← local_ladder,tensor_mul]
  congr 1
  funext j
  by_cases hj : j=i <;> simp [put,hj,h]

theorem site_factor (i : X) (M : Mat) (x y : X → ℂ) :
    amp (tensor (put i M)) x y =
      atSpin M (x i) (y i) * ∏ k ∈ univ.erase i, (1+x k*y k) := by
  rw [amp,tensor_formula,← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [put]
  exact prod_congr rfl fun k hk => by simp [put,(mem_erase.mp hk).1,atSpin_one]

theorem edge_factor {i j : X} (h : i ≠ j) (M N : Mat) (x y : X → ℂ) :
    amp (tensor (put i M) * tensor (put j N)) x y =
      atSpin M (x i) (y i) * atSpin N (x j) (y j) *
        ∏ k ∈ (univ.erase i).erase j, (1+x k*y k) := by
  rw [amp,tensor_mul,tensor_formula,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (show j ∈ univ.erase i from mem_erase.mpr ⟨h.symm,mem_univ _⟩),
    mul_assoc]
  have e : (∏ k ∈ (univ.erase i).erase j, atSpin (put i M k * put j N k) (x k) (y k)) =
      ∏ k ∈ (univ.erase i).erase j, (1+x k*y k) := by
    exact prod_congr rfl fun k hk => by
      rw [mem_erase,mem_erase] at hk
      simp [put,hk.1,hk.2.1,atSpin_one]
  rw [e]; simp [put,h,h.symm]

theorem put_one (i : X) : tensor (put i 1) = 1 := by
  have e : put i 1 = fun _ => 1 := by funext j; simp [put]
  rw [e,tensor_one]

omit [Fintype X] in
theorem spectators {x y : X → ℂ} (hx : Inside x) (hy : Inside y) (s : Finset X) :
    ∏ k ∈ s, (1+x k*y k) ≠ 0 :=
  prod_ne_zero_iff.mpr fun k _ => linear_ne one_ne_zero
    (by simpa only [norm_one] using (hx k).le) (hy k)

theorem gen_amp {A : Op X}
    (h : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ x y, Inside x → Inside y →
      amp 1 x y + (s:ℂ) * amp A x y ≠ 0) : Generates (changeBasis A) := by
  apply Generates.linear
  filter_upwards [h] with s hs
  left
  intro x y hx hy
  have he := hs x y hx hy
  rw [← amp_smul,← amp_add,amp,basis_add,basis_one,basis_smul,Complex.coe_smul] at he
  exact he

end XY.Square.Disk
