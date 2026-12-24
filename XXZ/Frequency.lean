module

public import XXZ.BestResponse

/-!
# Variation of the variational response with frequency
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset

variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

theorem value_expand (L : Form) (r : ℝ) (p : P) :
    value L r p = 2 * L p - (L (X*p^2)+r*L (p^2)) := by
  rw [value,add_mul,map_add,const_mul]

theorem Positive.anti (h : Positive L) (ha : 0 < a) (hab : a ≤ b) :
    response L b ≤ response L a := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p,rfl⟩
  apply le_trans _ (h.lower ha p)
  rw [value_expand,value_expand]
  linarith only [mul_le_mul_of_nonneg_right hab (h.sq p)]

theorem Positive.gain (h : Positive L) (ha : 0 < a) (hab : a ≤ b) :
    a*response L a ≤ b*response L b := by
  have hb := ha.trans_le hab
  rw [← le_div_iff₀' ha]
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p,rfl⟩
  rw [le_div_iff₀' ha]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.lower hb (C (a/b)*p)) hb.le)
  rw [value_expand,value_expand,mul_pow,← map_pow,mul_left_comm X,const_mul,const_mul,const_mul]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hab) (h.sx p)]

theorem Admissible.bound (h : Admissible M R L) : L 1 ≤ M := by
  simpa using (le_abs_self _).trans (h.moments 0)

theorem Admissible.frequency (h : Admissible M R L) (ha : 0 < a) (hab : a ≤ b) :
    |response L b - response L a| ≤ (b-a)*(M/a)/a := by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (h.pos.anti ha hab)),le_div_iff₀ ha]
  have ht := (h.pos.anti ha hab).trans
    ((h.pos.bounds ha).2.trans (div_le_div_of_nonneg_right h.bound ha.le))
  linarith only [h.pos.gain ha hab,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hab)]

end XY.Square.Spectral
