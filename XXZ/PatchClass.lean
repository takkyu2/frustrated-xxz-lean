module

public import XXZ.PatchLines

/-!
# A local response and its uniform approximation by extended drives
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

def SameClass (G : BulkOp) (A : Spot) (M R : ℝ) :=
  ∀ w, Passive G w → ∀ f : Mask, SmallMask f → Admissible M R (lines G w (spread f A))

theorem patch_class (h : PatchOp A) (hw : Passive (base t K μ) w)
    (hc : SameClass (base t K μ) A M R) :
    Admissible M R (patchLines (base t K μ) w A) := by
  constructor
  · intro p
    obtain ⟨ι,hi,f,hp,hf,he⟩ := h.matching t K μ (p^2)
    apply nonneg_of_mul_nonneg_right _ hp
    rw [← he]
    exact sum_nonneg fun i _ => (hc w hw _ (hf i)).square _
  · intro p
    obtain ⟨ι,hi,f,hp,hf,he⟩ := h.matching t K μ (X*p^2)
    apply nonneg_of_mul_nonneg_right _ hp
    rw [← he]
    exact sum_nonneg fun i _ => (hc w hw _ (hf i)).shift _
  intro k
  obtain ⟨ι,hi,f,hp,hf,he⟩ := h.matching t K μ (X^k)
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,← he,abs_of_pos hp]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => (hc w hw _ (hf i)).moments k)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem patch_common (h : PatchOp A) (t K μ : ℝ) :
    ∃ M R : ℝ, 0 ≤ M ∧ 0 < R ∧ ∀ w, Passive (base t K μ) w →
      Admissible M R (patchLines (base t K μ) w A) := by
  obtain ⟨M,R,hm,hr,hc⟩ := sign_class (base_local t K μ) h
  exact ⟨M,R,hm,hr,fun _ hw => patch_class h hw hc⟩

theorem point_average {ι : Type} [Fintype ι] {k : ι → Form} {L : Form}
    (hv : 0 < r) (hp : 0 < (Fintype.card ι:ℝ)) (ha : Admissible M R L)
    (hb : ∀ i, Admissible M R (k i)) (hf : Accurate M R r (ε*r) p)
    (he : ∑ i, k i (p*(1+remainder r p)) = (Fintype.card ι:ℝ) * L (p*(1+remainder r p))) :
    |(∑ i, response (k i) r) / (Fintype.card ι:ℝ) - response L r| ≤ ε := by
  have hl := sum_le_sum (s := univ) fun i _ => (hf.bounds hv (hb i)).1
  have hu := sum_le_sum (s := univ) fun i _ => (hf.bounds hv (hb i)).2
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_right₀ _ hv.ne'] at hu
  have hx := hf.bounds hv ha
  rw [mul_div_cancel_right₀ _ hv.ne'] at hx
  simp_rw [← value_remainder] at he
  rw [he] at hl hu
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_left hx.2 hp.le]
  linarith only [hu,mul_le_mul_of_nonneg_left hx.1 hp.le]

theorem patch_average (h : PatchOp A) (t K μ : ℝ) (hv : 0 < r) (he : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Mask),
      0 < (Fintype.card ι : ℝ) ∧ (∀ i, SmallMask (f i)) ∧
      ∀ w, Passive (base t K μ) w →
        |(∑ i, response (lines (base t K μ) w (spread (f i) A)) r) / (Fintype.card ι:ℝ)
        - response (patchLines (base t K μ) w A) r| ≤ ε := by
  obtain ⟨M,R,hm,hr,hc⟩ := sign_class (base_local t K μ) h
  obtain ⟨p,hf⟩ := accurate hm hr hv (mul_pos he hv)
  obtain ⟨ι,hi,f,hp,hh,ha⟩ := h.matching t K μ (p*(1+remainder r p))
  exact ⟨ι,hi,f,hp,hh,fun w hw => point_average hv hp (patch_class h hw hc)
    (fun i => hc w hw _ (hh i)) hf (ha w)⟩

end XY.Square.Pulse
