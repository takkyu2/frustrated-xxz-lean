module

public import XXZ.ResolventFit

/-!
# The variational resolvent is uniformly squeezed by polynomial residuals
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset

variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

structure Positive (L : Form) : Prop where
  sq : ∀ q, 0 ≤ L (q^2)
  sx : ∀ q, 0 ≤ L (X*q^2)

def value (L : Form) (r : ℝ) (p : P) := 2*L p - L ((X+C r)*p^2)

def response (L : Form) (r : ℝ) := sSup (Set.range (value L r))

theorem Admissible.pos (h : Admissible M R L) : Positive L := ⟨h.square,h.shift⟩

theorem value_remainder (L : Form) (r : ℝ) (p : P) :
    value L r p = L (p*(1+remainder r p)) := by
  rw [show p*(1+remainder r p) = p+p-(X+C r)*p^2 by unfold remainder; ring,
    map_sub,map_add,value,two_mul]

theorem value_compare (h : Positive L) (hr : 0 < r) (p q : P) :
    value L r q ≤ value L r p + L (remainder r p ^ 2)/r := by
  have h₁ := h.sq (remainder r p - C r*(q-p))
  rw [show (remainder r p - C r*(q-p))^2 = remainder r p ^ 2 +
      C r*(p*(1+remainder r p) - q*(1+remainder r q) - X*(q-p)^2) by
        unfold remainder; ring,map_add,const_mul,map_sub,map_sub,← value_remainder,
        ← value_remainder] at h₁
  apply (sub_le_iff_le_add'.mp _)
  rw [le_div_iff₀ hr]
  linarith only [h₁,mul_nonneg hr.le (h.sx (q-p))]

theorem Positive.upper (h : Positive L) (hr : 0 < r) (p : P) :
    response L r ≤ value L r p + L (remainder r p ^ 2)/r :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr (value_compare h hr p))

theorem Positive.lower (h : Positive L) (hr : 0 < r) (p : P) :
    value L r p ≤ response L r :=
  le_csSup ⟨_,Set.forall_mem_range.mpr (value_compare h hr 0)⟩ (Set.mem_range_self p)

theorem Positive.bounds (h : Positive L) (hr : 0 < r) :
    0 ≤ response L r ∧ response L r ≤ L 1/r :=
  ⟨by simpa [value] using h.lower hr 0,by simpa [value,remainder] using h.upper hr 0⟩

theorem Admissible.weighted (h : Admissible M R L) (hm : 0 ≤ M) (hr : 0 < R) :
    Admissible (M+8*M*R) (4*R) (L.comp (LinearMap.mul ℝ P (1+X))) := by
  constructor
  · intro p
    change 0 ≤ L ((1+X)*p^2)
    rw [add_mul,one_mul,map_add]
    exact add_nonneg (h.square _) (h.shift _)
  · intro p
    change 0 ≤ L ((1+X)*(X*p^2))
    rw [show (1+X)*(X*p^2) = X*p^2 + (X*p)^2 by ring,map_add]
    exact add_nonneg (h.shift _) (h.square _)
  intro k
  change |L ((1+X)*X^k)| ≤ _
  rw [add_mul,one_mul,← pow_succ',map_add,add_mul,add_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · refine (h.moments k).trans ?_
    gcongr
    linarith
  have hh := h.moments (k+1)
  rw [add_comm k,mul_assoc] at hh
  rw [add_comm k 1]
  apply (hh.trans (mul_le_mul_of_nonneg_left (split_fact hr 1 k) hm)).trans
  norm_num [Nat.factorial]
  exact le_of_eq (by ring)

end XY.Square.Spectral
