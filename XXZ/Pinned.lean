module

public import XXZ.Triples
public import XXZ.Marginal

/-!
# Positive diagonal products and their centered final factor
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Finset Matrix Diag

variable {X Y : Type} {s : Finset X} {i : X} {a : ℝ}

def score (s : Finset X) (σ : Config X) :=
  ∏ x ∈ s, if σ x then (4:ℝ) else 1

def pin (s : Finset X) (i : X) (a : ℝ) (σ : Config X) :=
  score s σ * ((if σ i then 1 else 0)-a)

theorem score_ge (s : Finset X) (σ : Config X) : 1 ≤ score s σ := by
  unfold score
  conv_lhs => rw [← Finset.prod_const_one (s := s) (M := ℝ)]
  exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun _ _ => by split <;> norm_num

theorem score_map (f : X ↪ Y) (s : Finset X) (σ : Config Y) :
    score (s.map f) σ = score s (σ ∘ f) := by simp [score]

theorem pin_map (f : X ↪ Y) (s : Finset X) (i : X) (a : ℝ) (σ : Config Y) :
    pin (s.map f) (f i) a σ = pin s i a (σ ∘ f) := by simp [pin,score_map]

variable [DecidableEq X]

theorem score_insert (hi : i ∉ s) (σ : Config X) :
    score (insert i s) σ = (if σ i then (4:ℝ) else 1) * score s σ := by
  rw [score,prod_insert hi,score]

theorem score_pin (hi : i ∉ s) (a : ℝ) (σ : Config X) :
    score (insert i s) σ = (1+3*a)*score s σ + 3 * pin s i a σ := by
  rw [score_insert hi,pin]
  cases σ i <;> simp <;> ring

variable [Fintype X] {m : Table X} {ψ : Wave X}

theorem mean_score_pin (m : Table X) (hi : i ∉ s) (a : ℝ) :
    Diag.mean m (score (insert i s)) =
      (1+3*a)*Diag.mean m (score s) + 3 * Diag.mean m (pin s i a) := by
  rw [show score (insert i s) = _ from funext (score_pin hi a),Diag.mean_add,Diag.mean_mul,Diag.mean_mul]

omit [DecidableEq X] in
theorem score_lower (h : m ∈ ensembles X) (s : Finset X) : 1 ≤ Diag.mean m (score s) := by
  rw [← Diag.mean_const h 1]
  exact Diag.mean_le (ensemble_family h) (fun _ _ => score_ge ..)

theorem center_pin (h : m ∈ ensembles X) (hi : i ∉ s) :
    ∃ a ∈ Set.Icc (0:ℝ) 1, Diag.mean m (pin s i a) = 0 := by
  have hp := score_lower h s
  have hs : 0 < Diag.mean m (score s) := by linarith
  have hl : Diag.mean m (score s) ≤ Diag.mean m (score (insert i s)) := by
    refine Diag.mean_le (ensemble_family h) fun σ _ => ?_
    rw [score_insert hi]
    split <;> linarith [score_ge s σ]
  have hu : Diag.mean m (score (insert i s)) ≤ 4 * Diag.mean m (score s) := by
    rw [← Diag.mean_mul]
    refine Diag.mean_le (ensemble_family h) fun σ _ => ?_
    rw [score_insert hi]
    split <;> linarith [score_ge s σ]
  let a := (Diag.mean m (score (insert i s))/Diag.mean m (score s) - 1)/3
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ((one_le_div hs).mpr hl)) (by norm_num)
  have hb : a ≤ 1 := by unfold a; linarith only [(div_le_iff₀ hs).mpr hu]
  refine ⟨a,⟨ha,hb⟩,?_⟩
  have he : (1+3*a)*Diag.mean m (score s) = Diag.mean m (score (insert i s)) := by
    unfold a; field_simp; ring
  linarith only [he,mean_score_pin m hi a]

omit [DecidableEq X] in
theorem ev_diag (ψ : Wave X) (F : Config X → ℝ) :
    ev ψ (Diag.op F) = (Diag.mean (pureMoments ψ) F:ℂ) := by
  simp only [ev,Diag.op,mulVec_diagonal,Diag.mean,Diag.prob_pure,Complex.ofReal_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,mul_comm]

omit [DecidableEq X] in
theorem diag_hermitian (F : Config X → ℝ) : (Diag.op F).IsHermitian := by
  unfold IsHermitian Diag.op
  ext σ τ : 1
  by_cases he : σ = τ
  · subst τ; simp
  · simp [he,Ne.symm he]

omit [DecidableEq X] in
theorem diag_fixed (F : Config X → ℝ) : Fixed (Diag.op F) := by
  unfold Fixed bar Diag.op
  ext σ τ : 1
  by_cases he : σ = τ
  · subst τ; simp
  · simp [he]

theorem score_path (s : Finset X) : Produces s (6*s.card) (Diag.op (score s)) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : Diag.op (score (∅ : Finset X)) = 1 := by simp [Diag.op,score]
    rw [he,card_empty,mul_zero]
    exact Produces.one _
  | @insert i s hi ih =>
    have he : Diag.op (score (insert i s)) = Diag.op (score s) * (1 + (3:ℂ) • hop i i) := by
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      funext σ
      rw [← mulVec_mulVec,Diag.op,Diag.op,mulVec_diagonal,mulVec_diagonal,Matrix.add_mulVec,
        Matrix.one_mulVec,Matrix.smul_mulVec,Pi.add_apply,Pi.smul_apply,number_action,
        score_insert hi]
      cases σ i <;> simp
      ring
    rw [he,card_insert_of_notMem hi,Nat.mul_succ]
    exact (ih.weaken (subset_insert _ _) le_rfl).mul (weight_path (mem_insert_self ..))

end XY.Square.Upper
