module

public import XXZ.PatchEnergy

/-!
# Full energy moments of local excitations from the commutator derivation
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

def actP (t K μ : ℝ) (p : P) := aeval (heat t K μ) p

theorem act_sum (t K μ : ℝ) (p q : P) (A : Spot) :
    actP t K μ (p+q) A = actP t K μ p A + actP t K μ q A := by rw [actP,map_add]; rfl

theorem act_mul (t K μ : ℝ) (p q : P) (A : Spot) :
    actP t K μ (p*q) A = actP t K μ p (actP t K μ q A) := by
  rw [actP,map_mul,mul_apply_eq_comp]; rfl

theorem act_const (t K μ a : ℝ) (A : Spot) :
    actP t K μ (C a) A = a • A := by
  rw [actP,aeval_C,Algebra.algebraMap_eq_smul_one]; rfl

theorem act_one (t K μ : ℝ) (A : Spot) : actP t K μ 1 A = A := by rw [actP,map_one]; rfl

theorem act_X (t K μ : ℝ) : actP t K μ X = heat t K μ := by rw [actP,aeval_X]

theorem act_switch (t K μ : ℝ) (p : P) (A : Spot) :
    actP t K μ p (heat t K μ A) = heat t K μ (actP t K μ p A) := by
  rw [← act_X,← act_mul,mul_comm,act_mul]

theorem PatchOp.act (ha : PatchOp A) (t K μ : ℝ) (p : P) : PatchOp (actP t K μ p A) := by
  induction p using poly_ind with
  | hc a => rw [act_const]; exact ha.real _
  | ha _ _ ih ik => rw [act_sum]; exact ih.plus ik
  | hx _ ih => rw [act_mul,act_X]; exact ih.heat _ _ _

theorem move_heat (h : Minimizes t K μ ω) (ha : PatchOp A) (hb : PatchOp B) :
    measureAt t K μ ω (star A * heat t K μ B) =
    measureAt t K μ ω (star (heat t K μ A) * B) := by
  have hh := stationary h (ha.adj.times hb)
  rw [heat_adj,neg_mul,map_neg]
  apply eq_neg_of_add_eq_zero_right
  simpa only [heat,d_mul,map_add] using hh

theorem move_act (h : Minimizes t K μ ω) (ha : PatchOp A) (hb : PatchOp B) (p : P) :
    measureAt t K μ ω (star A * actP t K μ p B) =
    measureAt t K μ ω (star (actP t K μ p A) * B) := by
  induction p using poly_ind generalizing A with
  | hc a =>
    rw [act_const,act_const,star_smul,star_trivial a,smul_mul_assoc,mul_smul_comm]
  | ha _ _ ih ik =>
    rw [act_sum,act_sum,star_add,mul_add,add_mul,map_add,map_add,ih ha,ik ha]
  | hx p ih =>
    rw [act_mul,act_mul,act_X,move_heat h ha (hb.act _ _ _ _),ih (ha.heat _ _ _),act_switch]

def full (t K μ : ℝ) (ω : State) (A : Spot) : Form where
  toFun p := measureAt t K μ ω (star A * actP t K μ p A)
  map_add' := by intro p q; rw [act_sum,mul_add,map_add]
  map_smul' := by
    intro r p
    rw [smul_eq_C_mul,act_mul,act_const,mul_smul_comm,map_smul]; rfl

theorem full_eq (t K μ : ℝ) (ω : State) (A : Spot) (p : P) :
    full t K μ ω A p = measureAt t K μ ω (star A * actP t K μ p A) := rfl

theorem full_one (t K μ : ℝ) (ω : State) (A : Spot) :
    full t K μ ω A 1 = measureAt t K μ ω (star A * A) := by rw [full_eq,act_one]

theorem full_shift (h : Minimizes t K μ ω) (ha : PatchOp A) (p : P) :
    full t K μ ω A (X*p^2) =
      measureAt t K μ ω (star (actP t K μ p A) * heat t K μ (actP t K μ p A)) := by
  rw [full_eq,pow_two,← mul_assoc,mul_comm X,mul_assoc,act_mul,act_mul,act_X,
    move_act h ha ((ha.act _ _ _ _).heat _ _ _)]

theorem full_positive (h : Minimizes t K μ ω) (ha : PatchOp A) :
    Positive (full t K μ ω A) := by
  constructor
  · intro p
    rw [full_eq,pow_two,act_mul,move_act h ha (ha.act _ _ _ _)]
    exact patch_positive h (ha.act _ _ _ _)
  intro p
  rw [full_shift h ha]
  exact patch_energy h (ha.act _ _ _ _)

end XY.Square.Pulse
