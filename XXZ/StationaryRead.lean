module

public import XXZ.TakeAway

/-!
# A zero-energy atom is the only obstruction to silence against all cheap sequences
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

variable {F : ℕ → Spot}

theorem heat_bound (hw : Minimizes t K μ ω) (ha : PatchOp A) (hb : PatchOp B) :
    (dot t K μ ω (heat t K μ A) B)^2 ≤ (fare t K μ ω A+1) * fare t K μ ω B := by
  let x := dot t K μ ω (heat t K μ A) B
  let a := fare t K μ ω A
  have hp : 0 < a+1 := add_pos_of_nonneg_of_pos (fare_nn hw ha) zero_lt_one
  let u := x/(a+1)
  have hu := fare_nn hw (hb.sub (ha.real u))
  have he : dot t K μ ω B (heat t K μ A) = x := dot_sym hw hb (ha.heat ..)
  have hk : dot t K μ ω A (heat t K μ B) = x := move_heat hw ha hb
  rw [fare,map_sub,map_smul,dot_sub,dot_diff,dot_real,dot_diff,dot_scaled,dot_scaled,he,hk] at hu
  change 0 ≤ fare t K μ ω B - u*x - u*(x-u*a) at hu
  change x^2 ≤ (a+1)*fare t K μ ω B
  have hz : u*(a+1) = x := div_mul_cancel₀ _ hp.ne'
  rw [← hz]
  apply le_of_mul_le_mul_right _ (inv_pos.mpr hp)
  rw [mul_comm (a+1),mul_assoc,mul_inv_cancel₀ hp.ne',mul_one,mul_pow,
    mul_assoc,sq,(show (a+1)^2 = (a+1)*(a+1) by ring),mul_assoc (a+1),mul_inv_cancel₀ hp.ne',mul_one]
  rw [← hz] at hu
  nlinarith only [hu,sq_nonneg u]

theorem silent_heat (hw : Minimizes t K μ ω) (ha : PatchOp A) :
    Silent t K μ ω (heat t K μ A) := by
  intro F hf
  exact small_of_sq (fun n => heat_bound hw ha (hf.patch n))
    (by simpa only [mul_zero] using hf.vanishes.const_mul (fare t K μ ω A+1))

theorem stationary_read (hw : Minimizes t K μ ω) (ha : PatchOp A)
    (hf : Cheap t K μ ω F) (p : P)
    (hl : Tendsto (fun n => dot t K μ ω A (F n)) atTop (𝓝 r)) :
    Tendsto (fun n => dot t K μ ω (actP t K μ p A) (F n)) atTop (𝓝 (p.eval 0*r)) := by
  induction p using poly_ind with
  | hc c =>
    simp only [act_const,dot_real,eval_C]
    exact hl.const_mul c
  | ha _ _ ih ik =>
    simp only [act_sum,dot_plus,eval_add,add_mul]
    exact ih.add ik
  | hx p _ =>
    rw [eval_mul,eval_X,zero_mul,zero_mul,act_mul,act_X]
    exact silent_heat hw (ha.act ..) F hf


end XY.Square.Pulse
