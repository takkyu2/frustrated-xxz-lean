module

public import XXZ.Control
public import XXZ.WindowLimit

/-!
# Cancelling the two nearest-neighbour gradient costs exactly
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r R ε : ℝ}

variable {d : Bool}

variable {C : Spot}

variable {η ξ : State} {x y : Cell}

open Selection

def mate (x y : Cell) := exciter true x + exciter true y

theorem mate_drive (x y : Cell) : Drive true (mate x y) :=
  (drive true x).add (drive true y)

theorem mate_eq (hw : Minimizes t K μ ω) (x y : Cell) :
    size t K μ ω (mate x y) + size t K μ ω (diff true x y) = 4 := by
  unfold mate diff
  rw [parallelogram,size_exciter hw,size_exciter hw]
  norm_num

def difference (t K μ : ℝ) (x y : Cell) (n : ℕ) (ω : State) :=
  rest t K μ (diff false x y) n ω - rest t K μ (mate x y) n ω

theorem difference_cont (t K μ : ℝ) (x y : Cell) (n : ℕ) :
    ContinuousOn (difference t K μ x y n) {ω | Minimizes t K μ ω} :=
  (rest_cont (diff_drive false x y) _ _ _ _).sub (rest_cont (mate_drive x y) _ _ _ _)

theorem difference_score (t K μ : ℝ) (x : Cell) (d : Bool) (n : ℕ) :
    Score t K μ (fun ω => difference t K μ x (x+step d) n ω + 8 * pair ω 0 (step d)) := by
  let y := x+step d
  apply ((sign_score (mate_drive x y) t K μ n).add
    (sign_score (diff_drive false x y) t K μ n)).equal
  intro ω h
  have he : x ≠ y := fun hh => step_ne d (by symm; simpa [y] using hh)
  have hp := pairCost_eq h he
  rw [pairCost,show pair ω x y = _ from pair_shift h.1 x (step d)] at hp
  simp only [ite_true,Bool.false_eq_true,ite_false,difference,← show x+step d = y from rfl] at *
  linarith only [hp,mate_eq h x (x+step d)]

def tiltDiff (t K μ : ℝ) (x : Cell) (n : ℕ) (ω : State) :=
  ∑ d : Bool, difference t K μ x (x+step d) n ω

theorem tilt_cont (t K μ : ℝ) (x : Cell) (n : ℕ) :
    ContinuousOn (tiltDiff t K μ x n) {ω | Minimizes t K μ ω} :=
  continuousOn_finsetSum _ (fun _ _ => difference_cont _ _ _ _ _ _)

theorem tilt_envelope (ht : 0 < t) (hk : |K| < 2*t) (μ : ℝ) (x : Cell) (n : ℕ) :
    Ray.Envelope (score t K μ (tiltDiff t K μ x n)) := by
  have hh := (Score.sum univ (fun d _ => difference_score t K μ x d n)).test
    (stays ht hk (-4) 0) 0
  have he : (fun ω => (∑ d, (difference t K μ x (x+step d) n ω + 8 * pair ω 0 (step d))) -
      densityEnergy (-4) 0 0 ω) = tiltDiff t K μ x n := by
    funext ω
    simp only [energy_formula,tiltDiff,sum_add_distrib,← mul_sum,coherence,pair]
    ring
  rwa [he] at hh

theorem difference_bound (hw : Minimizes t K μ ω) (x y : Cell) (n : ℕ) :
    |difference t K μ x y n ω| ≤ 4 := by
  have hx := mate_eq hw x y
  have hy := parallelogram t K μ ω (exciter false x) (exciter false y)
  rw [size_exciter hw,size_exciter hw] at hy
  have hh := rest_bounds hw (diff_drive false x y).patch n
  have hu := rest_bounds hw (mate_drive x y).patch n
  have he := size_nn hw ((drive false x).add (drive false y)).patch
  have hv := size_nn hw (diff_drive true x y).patch
  unfold difference
  unfold diff at *
  exact abs_le.mpr (by constructor <;> linarith only [hh.1,hh.2,hu.1,hu.2,hx,hy,he,hv])

theorem tilt_bound (hw : Minimizes t K μ ω) (x : Cell) (n : ℕ) :
    |tiltDiff t K μ x n ω| ≤ 8 := by
  rw [tiltDiff,Fintype.sum_bool]
  exact (abs_add_le _ _).trans ((add_le_add (difference_bound hw _ _ _)
    (difference_bound hw _ _ _)).trans_eq (by norm_num))


end XY.Square.Pulse
