module

public import XXZ.WideScalar

/-!
# Commutators of all local operators with a collective ladder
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

theorem wide_norm (L R : ℕ) (b : Bool) : ‖wide L R b‖ ≤ 1 := by
  rw [wide,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (volume_pos R)),
    inv_mul_le_iff₀ (volume_pos R),mul_one]
  exact (norm_sum_le _ _).trans (by
    refine (sum_le_sum fun i _ => ladder_op_norm _ b).trans ?_
    simp [volume])

theorem shift_norm (L R : ℕ) (b : Bool) (z : ℝ) : ‖shiftWide L R b z‖ ≤ 1 + |z| := by
  refine (norm_sub_le _ _).trans (add_le_add (wide_norm _ _ _) ?_)
  rw [norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem ad_collective {x : κ → X} (hx : Function.Injective x) (b : Bool)
    (y : X) (d : Bool) :
    ‖adOp (collective x b) (ladder y d)‖ ≤ 2 := by
  have hz (j : κ) (h : x j ≠ y) : adOp (ladder (x j) b) (ladder y d) = 0 := by
    rw [adOp,ladder_commute h,sub_self]
  rw [collective,sum_ad]
  by_cases h : ∃ i, x i = y
  · obtain ⟨i,rfl⟩ := h
    rw [sum_eq_single i (fun j _ hj => hz j (hx.ne hj)) (by simp),adOp]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    have hh := ladder_op_norm (x i) b
    have hk := ladder_op_norm (x i) d
    linarith only [mul_le_mul hh hk (norm_nonneg _) zero_le_one]
  rw [sum_eq_zero (fun j _ => hz j fun he => h ⟨j,he⟩),norm_zero]
  norm_num

theorem ad_chain {x : κ → X} (hx : Function.Injective x) (b : Bool) (w : Word X) :
    ‖adOp (collective x b) (wordOp w)‖ ≤ (w.length:ℝ)*2 := by
  induction w with
  | nil => simp [adOp]
  | cons u w ih =>
    obtain ⟨y,d⟩ := u
    rw [wordOp_cons,ad_product,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (word_norm w))) ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ladder_op_norm y d)))).trans ?_)
    linarith only [ad_collective hx b y d,ih]

theorem ad_patch (ha : Pulse.PatchOp A) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ L R b i, Function.Injective (project L ∘ (liftSite R)) →
      ‖adOp (collective (project L ∘ (liftSite R)) b) (A L i)‖ ≤ c := by
  induction ha with
  | atom u =>
    refine ⟨(u.length:ℝ)*2,by positivity,fun L R b i hh => ?_⟩
    exact (ad_chain hh b _).trans_eq (by simp [relabel])
  | plus _ _ ha hb =>
    obtain ⟨a,ha,h⟩ := ha
    obtain ⟨b,hb,k⟩ := hb
    refine ⟨a+b,by positivity,fun L R d i hh => ?_⟩
    rw [Pi.add_apply,Pi.add_apply,ad_linear]
    exact (norm_add_le _ _).trans (add_le_add (h _ _ _ _ hh) (k _ _ _ _ hh))
  | scale _ z ha =>
    obtain ⟨a,ha,h⟩ := ha
    refine ⟨‖z‖*a,by positivity,fun L R d i hh => ?_⟩
    rw [Pi.smul_apply,Pi.smul_apply,ad_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (h _ _ _ _ hh) (norm_nonneg _)

theorem shift_commutes (a : Series t K μ η) (ha : Pulse.PatchOp A)
    (b : Bool) (z : ℝ) (x : Cell) :
    Tendsto (fun j => ‖adOp (shiftWide (a.p j.2).L j.1 b z)
      (A (a.p j.2).L (project (a.p j.2).L x))‖) iter (𝓝 0) := by
  obtain ⟨c,_,hc⟩ := ad_patch ha
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (iter_in.mpr ?_)
    ((tendsto_const_nhds (x := c)).div_atTop (volume_atTop.comp iter_R))
  refine Eventually.of_forall fun R => ?_
  filter_upwards [a.grows.eventually (project_eventually_injective (liftSite R))] with i hi
  dsimp only [Function.comp_apply]
  rw [shiftWide,sub_ad,smul_ad,show ∀ {X : Type} [Fintype X] (B : Op X), adOp 1 B = 0 by
    intros; simp [adOp],smul_zero,sub_zero,wide,smul_ad,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (volume_pos R)),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hc _ _ _ _ hi) (inv_nonneg.mpr (volume_pos _).le)


end XY.Square.Selection
