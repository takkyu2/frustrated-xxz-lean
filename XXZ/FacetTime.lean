module

public import XXZ.FacetEntries

/-!
# The exact time transfer is real nonnegative and admits a Gram factorization
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset Matrix NormedSpace Mirror
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] {d : Cut X I} {A B F G : Op X} {P Q : Op I}

open Crown
open scoped ComplexOrder

theorem mesh_nn (ht : 0 < t) (hk : 2*t < K) (hp : 0 ≤ β) (L n : ℕ)
    (σ τ : Config (Site L)) : 0 ≤ mesh t K (Disk.dt n*β) L σ τ := by
  rw [mesh_entry]
  refine sum_nonneg fun l _ => ?_
  split
  · apply Complex.nonneg_iff.mpr
    refine ⟨?_,rfl⟩
    rw [Complex.ofReal_re]
    cases l with
    | none => exact zero_le_one
    | some m =>
      exact mul_nonneg (mul_nonneg (by unfold Disk.dt; positivity) hp) (rate_pos ht hk m).le
  exact le_rfl

theorem power_nn (ha : ∀ i j, 0 ≤ A i j) (n : ℕ) (i j : Config X) : 0 ≤ (A^n) i j := by
  induction n generalizing i j with
  | zero => rw [pow_zero,Matrix.one_apply]; split <;> simp
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih _ k) (ha k _)

theorem raw_nn (ht : 0 < t) (hk : 2*t < K) (hp : 0 ≤ β)
    (σ τ : Config (Site L)) : 0 ≤ raw t K β L σ τ := by
  have he := (show Continuous (fun B : Op (Site L) => B σ τ) from
    continuous_apply_apply _ _).continuousAt.tendsto.comp (mesh_limit t K β L)
  exact ge_of_tendsto he (Eventually.of_forall fun n =>
    power_nn (mesh_nn ht hk hp L n) n σ τ)

theorem raw_hermitian (t K β : ℝ) (L : ℕ) : (raw t K β L).IsHermitian := by
  rw [IsHermitian,raw,← Matrix.exp_conjTranspose,evolution_eq,Complex.coe_smul,
    conjTranspose_smul,conjTranspose_neg,(hamiltonian_hermitian ..).eq,star_trivial]

def slice (t K β : ℝ) (σ τ : Config (Site L)) := (raw t K β L σ τ).re

theorem slice_rev (t K β : ℝ) (σ τ : Config (Site L)) :
    slice t K β σ τ = slice t K β τ σ := by
  unfold slice
  conv_lhs => rw [← (raw_hermitian t K β L).eq,conjTranspose_apply,Complex.star_def,
    Complex.conj_re]

theorem slice_nn (ht : 0 < t) (hk : 2*t < K) (hp : 0 ≤ β)
    (σ τ : Config (Site L)) : 0 ≤ slice t K β σ τ :=
  (Complex.nonneg_iff.mp (raw_nn ht hk hp σ τ)).1

theorem slice_cast (ht : 0 < t) (hk : 2*t < K) (hp : 0 ≤ β)
    (σ τ : Config (Site L)) : (slice t K β σ τ : ℂ) = raw t K β L σ τ :=
  Complex.ext rfl (Complex.nonneg_iff.mp (raw_nn ht hk hp σ τ)).2

theorem time (t K β : ℝ) (L : ℕ) : Good (slice t K β (L:=L)) := by
  let T := raw t K (β/2) L
  have h : raw t K β L = T*Tᴴ := by
    rw [show Tᴴ = T from (raw_hermitian ..).eq]
    unfold T raw
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,← Complex.ofReal_add,
      add_halves]
  have g (k : Config (Site L)) : Good (fun x y => (T x k * conj (T y k)).re) := by
    convert (Good.atom (fun x => (T x k).re)).add (Good.atom (fun x => (T x k).im)) using 1
    funext x y
    simp [Complex.mul_re]
  simp only [show slice (L:=L) t K β = fun x y => ∑ k, (T x k * conj (T y k)).re by
    funext x y; rw [slice,h,Matrix.mul_apply,Complex.re_sum]; simp]
  exact Good.sum _ _ fun k _ => g k

end XY.Square.Facet
