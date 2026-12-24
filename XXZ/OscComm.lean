module

public import XXZ.TraceLimit
public import XXZ.XBlock

/-!
# A single-bit oscillation bound controls the commutator on every local insertion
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


theorem ladder_op_norm (x : X) (b : Bool) : ‖ladder x b‖ ≤ 1 :=
  norm_by_mass zero_le_one (fun u => by simpa using ladder_contracts x b u)

theorem small_ladder {F : Config X → ℝ} (he : 0 ≤ ε) (h : Small F ε)
    (x : X) (b : Bool) : ‖adOp (Diag.op F) (ladder x b)‖ ≤ ε := by
  refine norm_by_mass he fun u => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ladder_contracts x b u) (sq_nonneg ε))
  rw [mass,mass,mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [adOp,sub_mulVec,Pi.sub_apply,← mulVec_mulVec,← mulVec_mulVec,Diag.op,
    mulVec_diagonal,ladder_apply,ladder_apply]
  split
  · rw [mulVec_diagonal,← sub_mul,← Complex.ofReal_sub,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (sq_nonneg _)
    exact h x σ _ fun j hj => by simp [hj]
  simp

theorem field_ladder (x : X) (b : Bool) :
    ‖adOp (XY.transverse X) (ladder x b)‖ ≤ 4 := by
  rw [XY.transverse,sum_ad,sum_eq_single x]
  · have hh := ladder_op_norm x false
    have hb := ladder_op_norm x b
    have ha : ‖ladder x false + (ladder x false)ᴴ‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [l2_opNorm_conjTranspose]
      linarith
    rw [adOp]
    exact (norm_sub_le _ _).trans (by
      apply le_trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) (by norm_num)))
        ((norm_mul_le _ _).trans (mul_le_mul hb ha (norm_nonneg _) (by norm_num))))
      norm_num)
  · intro y _ hy
    rw [ladder_adj,adOp,add_mul,mul_add,ladder_commute hy,ladder_commute hy,sub_self]
  simp

def Box.delta (q : Box t K μ) := q.H - hamiltonian t K μ q.L

theorem Box.eps (q : Box t K μ) : 0 ≤ q.ε := q.field.le.trans q.bound

theorem Box.delta_ladder (q : Box t K μ) (x : Site q.L) (b : Bool) :
    ‖adOp q.delta (ladder x b)‖ ≤ 5*q.ε := by
  have he : q.delta = Diag.op q.F - (q.h:ℂ) • XY.transverse (Site q.L) := by
    unfold Box.delta Box.H changed fieldOp
    abel
  rw [he,sub_ad,smul_ad]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q.field]
  linarith only [small_ladder q.eps q.small x b,
    mul_le_mul_of_nonneg_left (field_ladder x b) q.field.le,q.bound]

theorem Box.delta_word (q : Box t K μ) (w : Word (Site q.L)) :
    ‖adOp q.delta (wordOp w)‖ ≤ (w.length:ℝ)*5*q.ε := by
  induction w with
  | nil => simp [adOp]
  | cons u w ih =>
    obtain ⟨x,b⟩ := u
    rw [wordOp_cons,ad_product,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (word_norm w))) ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ladder_op_norm x b)))).trans ?_)
    linarith only [q.delta_ladder x b,ih]

theorem patch_cost (ha : PatchOp A) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ L x, ‖A L x‖ ≤ c ∧
      ∀ (q : Box t K μ) (i : Site q.L), ‖adOp q.delta (A q.L i)‖ ≤ c*q.ε := by
  induction ha with
  | atom u =>
    refine ⟨1+u.length*5,by positivity,fun L x => ⟨(word_norm _).trans (by simp),?_⟩⟩
    intro q i
    refine (q.delta_word _).trans (mul_le_mul_of_nonneg_right ?_ q.eps)
    simp [relabel]
  | plus _ _ ha hb =>
    obtain ⟨a,ha,h⟩ := ha
    obtain ⟨b,hb,k⟩ := hb
    refine ⟨a+b,by positivity,fun L x =>
      ⟨(norm_add_le _ _).trans (add_le_add (h L x).1 (k L x).1),fun q i => ?_⟩⟩
    rw [Pi.add_apply,Pi.add_apply,ad_linear,add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((h L x).2 q i) ((k L x).2 q i))
  | scale _ z ha =>
    obtain ⟨a,ha,h⟩ := ha
    refine ⟨‖z‖*a,by positivity,fun L x => ⟨?_,fun q i => ?_⟩⟩
    · rw [Pi.smul_apply,Pi.smul_apply,norm_smul]
      exact mul_le_mul_of_nonneg_left (h L x).1 (norm_nonneg _)
    rw [Pi.smul_apply,Pi.smul_apply,ad_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h L x).2 q i) (norm_nonneg _)


end XY.Square.Selection
