module

public import XXZ.FacetTime

/-!
# Space reflection for a cyclic word of arbitrary length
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

abbrev Stripe (I : Type) (m : ℕ) := Fin m → Config I

def halfSpace (d : Cut X I) (m : ℕ) : (Stripe I m × Stripe I m) ≃ Stripe X m where
  toFun p i := d.bits (p.1 i,p.2 i)
  invFun w := (fun i => (d.bits.symm (w i)).1,fun i => (d.bits.symm (w i)).2)
  left_inv p := by ext <;> simp
  right_inv w := by ext; simp

variable {m : ℕ} [NeZero m]

def cycle (t K β : ℝ) (w : Film L m) := ∏ i, slice t K β (w i) (w (i+1))

theorem cycle_nn (ht : 0 < t) (hk : 2*t < K) (hp : 0 ≤ β) (w : Film L m) :
    0 ≤ cycle t K β w := prod_nonneg fun _ _ => slice_nn ht hk hp _ _

theorem cycle_space (ho : Even (L+3)) (a : Bool) (z : Site L)
    (ht : 0 ≤ t) (hk : 0 ≤ K) (hp : 0 ≤ β) :
    split (halfSpace (Mirror.line ho a z) m) (cycle t K β) := by
  let d := Mirror.line ho a z
  let f (i : Fin m) (x : Stripe {u // near a z u} m) := (x i,x (i+1))
  exact Good.prod (fun i x y => entry d (raw t K β L) (f i x) (f i y)) univ
    (fun i _ => (space ho a z ht hk hp).entry_good.comp (f i))

theorem cycle_sum (ht : 0 < t) (hk : 2*t < K) (hp : 0 ≤ β) (m : ℕ) [NeZero m] :
    ∑ w : Film L m, cycle t K β w = Crown.moment t K 0 (m*β) L := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    have he := circle (raw t K β L) (fun _ => 1) m
    have heq : raw t K β L ^ (m+1) = raw t K ((↑(m+1:ℕ):ℝ)*β) L := by
      rw [raw,raw,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Complex.ofReal_mul,
        Complex.ofReal_natCast]
    rw [heq] at he
    have hr (w : Film L (m+1)) : ∏ i, raw t K β L (w i) (w (i+1)) = (cycle t K β w:ℂ) := by
      simp only [cycle,Complex.ofReal_prod,slice_cast ht hk hp]
    simp only [mul_one,hr,← Complex.ofReal_sum] at he
    simp only [Crown.moment,mul_zero,zero_mul,Real.exp_zero,mul_one]
    simpa only [Complex.re_sum,Complex.ofReal_re] using (congrArg Complex.re he.symm)

end XY.Square.Facet
