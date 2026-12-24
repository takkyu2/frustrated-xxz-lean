module

public import XXZ.Measured

/-!
# A common factorial moment class for bounded families of probes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

open Polynomial Spectral

variable {A B G T : BulkOp} {w : Observer} {p q : P} {a b c : ℝ} {d e : ℕ}

def pref (d : ℕ) (a b : ℝ) := 9*(d:ℝ)*(4*d*a)*b^2
def radius (d : ℕ) (a : ℝ) := 1 + 4*(4*(d:ℝ)*a)^2

theorem conversion (ha : 0 ≤ a) (_hb : 0 ≤ b) (d k : ℕ) :
    2 * (↑((2*k+1+1)*d) + (d:ℝ)) *
    ((4*d*a)^(2*k+1) * ((2*k+1).factorial:ℝ) * b) * b / 2 ≤
      pref d a b * radius d a ^ k * (2*k).factorial := by
  have hl : 2*(k:ℝ)+3 ≤ 3*2^k := by
    induction k with
    | zero => norm_num
    | succ k ih => push_cast; rw [pow_succ]; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Nat.factorial_succ,pow_succ (4*(d:ℝ)*a),pow_mul]
  push_cast
  calc
    _ = (2*k+3:ℝ)*(2*k+1) * (d*(4*d*a)*b^2) * ((4*d*a)^2)^k * (2*k).factorial := by ring
    _ ≤ (3*2^k)*(3*2^k) * (d*(4*d*a)*b^2) * ((4*d*a)^2)^k * (2*k).factorial := by
      gcongr; linarith
    _ = pref d a b * (4*(4*d*a)^2)^k * (2*k).factorial := by
      unfold pref
      rw [mul_pow 4,show (4:ℝ)^k = 2^k * 2^k by rw [← mul_pow]; norm_num]
      ring
    _ ≤ _ := by
      unfold pref radius
      gcongr
      exact le_add_of_nonneg_left zero_le_one

theorem Passive.classifyLines (h : Passive G w)
    (hg : ∀ L, Budget d a (G L)) (ha : ∀ L, Budget d b (A L)) :
    Admissible (pref d a b) (radius d a) (lines G w A) := by
  have hh := h.positive (A := A) ⟨d,b,ha⟩
  refine ⟨hh.sq,hh.sx,fun k => ?_⟩
  rw [lines_X,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans _ (conversion (hg 0).1 (ha 0).1 d k)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply h.bound _ ((2*k+1+1)*d+d)
  intro L
  rw [bracket_apply,comm_power]
  exact ((hg L).terms (ha L) (2*k+1)).ad (ha L).adj

theorem common_class (hg : LocalSum G) (ha : LocalSum A) :
    ∃ M R : ℝ, 0 ≤ M ∧ 0 < R ∧ ∀ w, Passive G w →
      Admissible M R (lines G w A) := by
  obtain ⟨d,a,hg⟩ := hg
  obtain ⟨e,b,ha⟩ := ha
  have hg' := (hg 0).1
  have ha' := (ha 0).1
  refine ⟨pref (max d e) a b,radius (max d e) a,
    by unfold pref; positivity,by unfold radius; positivity,fun w h => ?_⟩
  exact h.classifyLines (fun L => (hg L).mono (le_max_left _ _) le_rfl)
    (fun L => (ha L).mono (le_max_right _ _) le_rfl)

end XY.Square.Pulse
