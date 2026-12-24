module

public import XXZ.BestResponse

/-!
# One fit controls both the effective interaction and its drift term
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset

variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

def Accurate (M R r ε : ℝ) (p : P) :=
  ∀ L : Form, Admissible M R L → L (remainder r p ^ 2) ≤ ε ∧
    L (X * remainder r p ^ 2) ≤ ε

theorem accurate (hm : 0 ≤ M) (hr : 0 < R) (hv : 0 < r) (he : 0 < ε) :
    ∃ p, Accurate M R r ε p := by
  obtain ⟨p,hp⟩ := fit (M := M+8*M*R) (R := 4*R) (by positivity) (by positivity) hv he
  refine ⟨p,?_⟩
  intro L h
  have hh : L ((1+X)*remainder r p^2) ≤ ε := hp _ (h.weighted hm hr)
  rw [add_mul,one_mul,map_add] at hh
  exact ⟨(le_add_of_nonneg_right (h.shift _)).trans hh,
    (le_add_of_nonneg_left (h.square _)).trans hh⟩

theorem Accurate.bounds (hp : Accurate M R r ε p) (hv : 0 < r)
    (h : Admissible M R L) :
    value L r p ≤ response L r ∧ response L r ≤ value L r p + ε/r :=
  ⟨h.pos.lower hv _, (h.pos.upper hv _).trans
    (add_le_add_right (div_le_div_of_nonneg_right (hp L h).1 hv.le) _)⟩

theorem Accurate.sandwich (hp : Accurate M R r ε p) (hv : 0 < r)
    (h : Admissible M R L) :
    |value L r p - response L r| ≤ ε/r ∧
    |value L r p + L (remainder r p ^ 2)/r - response L r| ≤ ε/r := by
  obtain ⟨hl,hu⟩ := hp.bounds hv h
  have he := h.pos.upper hv p
  have hk := div_le_div_of_nonneg_right (hp L h).1 hv.le
  constructor <;> rw [abs_le] <;> constructor <;> linarith

end XY.Square.Spectral
