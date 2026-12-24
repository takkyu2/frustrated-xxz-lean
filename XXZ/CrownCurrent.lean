module

public import XXZ.CrownRandom

/-!
# Charge conservation on each time cut and the bipartite sign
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


variable {n : ℕ} [NeZero n] {u : Story L n} {v : Film L n}

theorem fixed_particle (hv : Compatible u v) (i : Fin n) :
    particle (v i) = particle (v 0) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← Fin.coeSucc_eq_succ,← particle_eq (hv _)]
      exact ih

def sign (ho : 2 ∣ L+3) (x : Site L) : ℤ := if shade ho x = 0 then 1 else -1
def spin (b : Bool) : ℤ := if b then 1 else -1

variable (ho : 2 ∣ L+3)

theorem signed_bit (σ : Config (Site L)) (x : Site L) :
    2 * deltaBit (dye ho σ x) - 1 = sign ho x * spin (σ x) := by
  by_cases h : shade ho x = 0 <;> cases h' : σ x <;>
    norm_num [dye,h,h',deltaBit,sign,spin]

theorem signed_particle (σ : Config (Site L)) :
    2 * particle (dye ho σ) = ((∑ x, sign ho x * spin (σ x):ℤ):ℝ) := by
  simp_rw [← signed_bit]
  rw [sum_sub_distrib,← Finset.mul_sum,← countBits,sum_const,card_univ,nsmul_eq_mul,mul_one]
  unfold particle volume
  push_cast
  ring

theorem sign_total : ∑ x, sign ho x = 0 := by
  let a : Config (Site L) := fun _ => true
  have hw : walls (dye ho a) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e
    apply (dye_pair ho e (dye ho a)).mp
    rw [dye_dye]
  have hz := charge_le (dye ho a)
  rw [hw,card_empty,Nat.cast_zero] at hz
  have he := signed_particle ho a
  simp only [a,spin,ite_true,mul_one,particle] at he
  exact_mod_cast (show ((∑ x, sign ho x:ℤ):ℝ) = 0 from by
    have := abs_nonneg ((countBits (dye ho a):ℝ) - volume L / 2)
    have hg : ((countBits (dye ho a):ℝ) - volume L / 2) = 0 := abs_eq_zero.mp (le_antisymm (by linarith) this)
    rw [← he,hg,mul_zero])

end XY.Square.Crown
