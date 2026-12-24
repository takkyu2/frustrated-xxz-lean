module

public import XXZ.TraceSplit

/-!
# Heat trace of disjoint periodic blocks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Heat

open Matrix Finset
open scoped Matrix.Norms.Operator

variable {t K μ β r h : ℝ} {L M N : ℕ}
  {X Y I : Type} [Fintype X] [Fintype Y] {A B H : Op X}

variable {f : I → X ↪ Y}

def Apart (f : I → X ↪ Y) := ∀ i j, i ≠ j → ∀ x y, f i x ≠ f j y

open NormedSpace in
theorem trace_pow (hf : Apart f) (s : Finset I) (A : Op X) :
    (Fintype.card (Config X) : ℂ)^s.card * (exp (∑ i ∈ s, extendOp (f i) A)).trace =
      (exp A).trace^s.card * (Fintype.card (Config Y) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have hc (C) : Commute (extendOp (f i) C) (∑ j ∈ s, extendOp (f j) A) := by
      apply Commute.sum_right
      intro j hj
      exact disjoint_commute _ _ _ _ (hf i j (by rintro rfl; contradiction))
    rw [card_insert_of_notMem h,pow_succ,sum_insert h,Matrix.exp_add_of_commute _ _ (hc _),
      embed_exp,mul_assoc,trace_split _ (fun C => (hc C).exp_right),← mul_assoc,
      mul_comm _ (exp A).trace,mul_assoc,ih,pow_succ]
    ring

variable [Fintype I]
def copies (f : I → X ↪ Y) (A : Op X) := ∑ i, extendOp (f i) A

theorem copies_self (f : I → X ↪ Y) (h : A.IsHermitian) : (copies f A).IsHermitian := by
  simp only [Matrix.IsHermitian,copies,conjTranspose_sum,← extend_adj,h.eq]

theorem trace_copies (hf : Apart f) (hc : Fintype.card Y = Fintype.card I * Fintype.card X)
    (A : Op X) : (NormedSpace.exp (copies f A)).trace = (NormedSpace.exp A).trace^Fintype.card I := by
  have hd : (Fintype.card (Config Y) : ℂ) = (Fintype.card (Config X) : ℂ)^Fintype.card I := by
    have he (V : Type) [Fintype V] : Fintype.card (Config V) = 2^Fintype.card V := by simp [Config]
    rw [he,he,hc,mul_comm (Fintype.card I),pow_mul,Nat.cast_pow]
  have hv := trace_pow hf univ A
  rw [card_univ,hd,mul_comm] at hv
  exact mul_right_cancel₀ (pow_ne_zero _
    (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (Config X) : ℂ) ≠ 0)) hv

theorem log_copies (hf : Apart f) (hc : Fintype.card Y = Fintype.card I * Fintype.card X)
    (ha : A.IsHermitian) (β : ℝ) :
    Real.log (Z β (copies f A)) = Fintype.card I * Real.log (Z β A) := by
  have he : (NormedSpace.exp ((-(β:ℂ)) • A)).trace = (Z β A : ℂ) := by
    rw [Z_eq ha,← Complex.ofReal_neg,resolve_exp ha,trace_resolve_one,partition,
      Complex.ofReal_sum]
  have hs : (-(β:ℂ)) • copies f A = copies f ((-(β:ℂ)) • A) := by
    simp only [copies,extend_smul,smul_sum]
  rw [Z,hs,trace_copies hf hc,he,← Complex.ofReal_pow,Complex.ofReal_re,Real.log_pow]

end Heat

end XY.Square
