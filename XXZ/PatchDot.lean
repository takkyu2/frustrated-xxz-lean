module

public import XXZ.TurnEnergy

/-!
# The real inner product and energy of local vectors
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

variable {p q : P} {r M R ε : ℝ}

variable {d : Bool}

variable {C : Spot}

def dot (t K μ : ℝ) (ω : State) (A B : Spot) := measureAt t K μ ω (star A * B)

def size (t K μ : ℝ) (ω : State) (A : Spot) := dot t K μ ω A A

def fare (t K μ : ℝ) (ω : State) (A : Spot) := dot t K μ ω A (heat t K μ A)

section identities

variable (t K μ : ℝ) (ω : State) (A B C : Spot) (s : ℝ)

theorem dot_plus : dot t K μ ω (A+B) C = dot t K μ ω A C + dot t K μ ω B C := by
  rw [dot,dot,dot,star_add,add_mul,map_add]

theorem dot_sub : dot t K μ ω (A-B) C = dot t K μ ω A C - dot t K μ ω B C := by
  rw [dot,dot,dot,star_sub,sub_mul,map_sub]

theorem dot_real : dot t K μ ω (s • A) B = s * dot t K μ ω A B := by
  rw [dot,dot,star_smul,star_trivial s,smul_mul_assoc,map_smul,smul_eq_mul]

theorem dot_i : dot t K μ ω (Complex.I • A) (Complex.I • B) = dot t K μ ω A B := by
  rw [dot,dot,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.star_def,Complex.conj_I,
    neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem dot_add : dot t K μ ω A (B+C) = dot t K μ ω A B + dot t K μ ω A C := by
  rw [dot,dot,dot,mul_add,map_add]

theorem dot_diff : dot t K μ ω A (B-C) = dot t K μ ω A B - dot t K μ ω A C := by
  rw [dot,dot,dot,mul_sub,map_sub]

theorem dot_scaled : dot t K μ ω A (s • B) = s * dot t K μ ω A B := by
  rw [dot,dot,mul_smul_comm,map_smul,smul_eq_mul]

theorem size_full : size t K μ ω A = full t K μ ω A 1 := (full_one ..).symm

theorem size_act (p : P) (h : Minimizes t K μ ω) (ha : PatchOp A) :
    size t K μ ω (actP t K μ p A) = full t K μ ω A (p^2) := by
  rw [full_eq,pow_two,act_mul,move_act h ha (ha.act _ _ _ _)]
  rfl

theorem size_i : size t K μ ω (Complex.I • A) = size t K μ ω A := dot_i ..

theorem fare_i : fare t K μ ω (Complex.I • A) = fare t K μ ω A := by
  rw [fare,heat,d_smul,dot_i]; rfl

end identities

theorem dot_sym (h : Minimizes t K μ ω) (ha : PatchOp A) (hb : PatchOp B) :
    dot t K μ ω A B = dot t K μ ω B A := by
  rw [dot,dot,← patch_sym h (ha.adj.times hb),star_mul,star_star]

theorem size_nn (h : Minimizes t K μ ω) (ha : PatchOp A) : 0 ≤ size t K μ ω A :=
  patch_positive h ha

theorem fare_nn (h : Minimizes t K μ ω) (ha : PatchOp A) : 0 ≤ fare t K μ ω A :=
  patch_energy h ha

theorem dot_cs (h : Minimizes t K μ ω) (ha : PatchOp A) (hb : PatchOp B) :
    (dot t K μ ω A B)^2 ≤ size t K μ ω A * (size t K μ ω B + 1) := by
  let r := dot t K μ ω A B / (size t K μ ω B + 1)
  have hh := size_nn h (ha.sub (hb.real r))
  rw [size,dot_sub,dot_diff,dot_diff,dot_real,dot_scaled,dot_real,dot_scaled,
    dot_sym h hb ha] at hh
  change 0 ≤ size t K μ ω A - r * dot t K μ ω A B -
    (r * dot t K μ ω A B - r * (r * size t K μ ω B)) at hh
  have hu : 0 < size t K μ ω B + 1 := by have := size_nn h hb; positivity
  have hr : r * (size t K μ ω B + 1) = dot t K μ ω A B := div_mul_cancel₀ _ hu.ne'
  rw [← hr] at hh ⊢
  linarith only [mul_nonneg hh hu.le,mul_nonneg (sq_nonneg r) hu.le]

end XY.Square.Pulse
