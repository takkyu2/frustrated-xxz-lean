module

public import XXZ.TestLimit
public import XXZ.Balance

/-!
# Transverse mean and directional response of the readout
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}

variable {a : Series t K μ η} {F : ℕ → Spot}
variable {ι : Type} [Fintype ι] {u : κ → Waves a} {r : ℝ}

open Coins
variable {D : ℝ}
variable {s : Scale κ C}

theorem Regular.x (hs : Regular a u s) (hu : Bundle a u C) (x : Cell) :
    Tendsto (fun p => (moment (family (tests s u p)) (pauliX (pos a p x))).re)
      iter (𝓝 (transverse η)) := by
  apply shift_limit (g := fun p => (moment (family (columns s u p)) (pauliX (pos a p x))).re)
  · have he (p) (b) : moment (family (columns s u p)) (ladder (pos a p x) b) =
        family (columns s u p) (relabel (pos a p) [(x,b)]) := by
      rw [← Rep.word (ensemble_family (normalized (hu.columns_unit s p)))]
      simp [relabel,wordOp_cons]
    have ht (b) : η [(x,b)] = η [(0,b)] := by simpa using a.ti.2 x [(0,b)]
    simp only [pauliX,moment_add,he,Complex.add_re,transverse,← ht]
    exact (hu.word s [(x,false)]).add (hu.word s [(x,true)])
  intro k
  have hh := ((hs k).flip x).const_mul (rate κ (s.n k))
  rw [mul_zero] at hh
  exact squeeze_zero_norm (fun i => by
    rw [Real.norm_eq_abs]
    exact report_x (hu.columns_unit s (k,i)) _ _) hh

def strength (s : Scale κ C) (u : κ → Waves a) (p : ℕ × ℕ) (j : κ) (x : Cell) :=
  ∑ α, coef s u p α j * (ev (tests s u p α) (pauliX (pos a p x))).re

def crossX (u : κ → Waves a) (i : ℕ) (j : κ) (x : Cell) :=
  (br (pauliX (project (a.p i).L x) *ᵥ (a.p i).v) (u j i)).re

theorem Regular.response (hs : Regular a u s) (hu : Bundle a u C) (j : κ) (x : Cell) (k : ℕ) :
    Tendsto (fun i => strength s u (k,i) j x - crossX u i j x) atTop (𝓝 0) := by
  let r := s.r k
  let n := s.n k
  have hr : 0 < r := s.positive k
  have hh := (((hs k).flip x).const_mul (chargeRead κ n (fun α => out (α j)) + 1)).const_mul
    ((1/2*r)⁻¹)
  rw [mul_zero,mul_zero] at hh
  apply squeeze_zero_norm _ hh
  intro i
  have he := report_cross (s.length k) (entries_plain a u r i)
    (project (a.p i).L x) j
  rw [entries_cross] at he
  let d := reserve a u r i * r
  have hp : 1/2*r ≤ d := mul_le_mul_of_nonneg_right (hu.reserve_lb (s.small k) i) hr.le
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hp
  rw [Real.norm_eq_abs,le_inv_mul_iff₀ (by positivity : 0 < 1/2*r)]
  refine (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans ?_
  rw [← abs_of_pos hd,← abs_mul,mul_sub,strength,mul_sum]
  have hf (α : Outputs s (k,i)) : d * coef s u (k,i) α j = out (α j) :=
    mul_div_cancel₀ _ hd.ne'
  simp_rw [← mul_assoc,hf]
  exact he

theorem located_diff (q : Box t K μ) (y x z : Cell) :
    located q (Pulse.diff true x z) y =
      pauliX (project q.L (y+x)) *ᵥ q.v - pauliX (project q.L (y+z)) *ᵥ q.v := by
  rw [Pulse.diff,located_sub]
  simp only [located,act,Pulse.exciter,ite_true,Pi.add_apply,
    Pulse.letter,shiftMap,pauliX,project_add]

theorem Regular.read (hs : Regular a u s) (hu : Bundle a u C) {j : κ} {x y z : Cell}
    (hj : Shadow a (Pulse.diff true x z) y C (u j)) :
    Tendsto (fun p => strength s u p j (y+x) - strength s u p j (y+z))
      iter (𝓝 (residue t K μ (Pulse.diff true x z) η)) := by
  have hr := hj.reads
  simp only [located_diff,sub_br,Complex.sub_re] at hr
  apply shift_limit (g := fun p => crossX u p.2 j (y+x) - crossX u p.2 j (y+z)) (hr.comp iter_i)
  intro k
  have he := (hs.response hu j (y+x) k).sub (hs.response hu j (y+z) k)
  rw [sub_zero] at he
  exact he.congr (fun i => by dsimp; ring)


end XY.Square.Selection
