module

public import XXZ.CrownCurrent

/-!
# Integer winding of any component and independence of the time cut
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


variable {n : ℕ} [NeZero n] (ho : 2 ∣ L+3) (u : Story L n)

def winding (ho : 2 ∣ L+3) (u : Story L n) (r : Component u) (i : Fin n) : ℤ :=
  ∑ x, if node u i x = r then sign ho x else 0

def spot (r : Component u) : Component u → Bool := fun s => decide (s = r)

theorem signed_spot (r : Component u) (i : Fin n) :
    particle (paint ho (color u (spot u r)) i) = winding ho u r i := by
  have he (x : Site L) : sign ho x * spin (color u (spot u r) i x) =
      2 * (if node u i x = r then sign ho x else 0) - sign ho x := by
    by_cases h : node u i x = r <;> simp [spot,spin,color,h]
    ring
  have hh := signed_particle ho (color u (spot u r) i)
  simp_rw [he] at hh
  rw [sum_sub_distrib,← Finset.mul_sum,sign_total,sub_zero,← winding] at hh
  push_cast at hh
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hh

theorem winding_fixed (r : Component u) (i : Fin n) :
    winding ho u r i = winding ho u r 0 := by
  have hv := (valid_iff ho _ _).mpr (valid_color u (spot u r))
  have he := fixed_particle hv i
  rw [signed_spot,signed_spot] at he
  exact_mod_cast he

theorem winding_meets (r : Component u) (hr : winding ho u r 0 ≠ 0) (i : Fin n) :
    ∃ x : Site L, node u i x = r := by
  by_contra! hs
  apply hr
  rw [← winding_fixed ho u r i]
  simp [winding,hs]

theorem sign_expand (f : Component u → Bool) (i : Fin n) :
    2 * particle (paint ho (color u f) i) =
      ((∑ r, winding ho u r 0 * spin (f r):ℤ):ℝ) := by
  change 2 * particle (dye ho (color u f i)) = _
  rw [signed_particle]
  simp_rw [← winding_fixed ho u _ i,winding,Finset.sum_mul]
  rw [sum_comm (s:=univ) (t:=univ)]
  simp [ite_mul,color]

end XY.Square.Crown
