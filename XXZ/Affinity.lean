module

public import XXZ.AngularLimit
public import XY.Fourier

/-!
# Real neutral moments and determination by occupation probabilities
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Switch

variable {X : Type} [Fintype X] {t K μ : ℝ} {ω η : State}

theorem num_diag (X : Type) [Fintype X] :
    numOp X = Matrix.diagonal (fun σ => (countBits σ : ℂ)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [number_act,Matrix.mulVec_diagonal]

theorem weight_neutral (w : Word X) (hw : diff w = 0) (σ τ : Config X)
    (hne : wordOp w σ τ ≠ 0) : countBits σ = countBits τ := by
  have he := comm_num_word w
  rw [hw,Int.cast_zero,zero_smul,sub_eq_zero,num_diag] at he
  have hh := congrArg (fun A : Op X => A σ τ) he
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at hh
  rw [mul_comm (wordOp w σ τ)] at hh
  exact_mod_cast mul_right_cancel₀ hne hh

theorem word_binary (w : Word X) (σ τ : Config X) :
    wordOp w σ τ = 0 ∨ wordOp w σ τ = 1 := by
  induction w generalizing σ with
  | nil => by_cases he : σ = τ <;> simp [he]
  | cons z w ih =>
    obtain ⟨x,b⟩ := z
    rw [wordOp_cons]
    change (ladder x b *ᵥ (fun α => wordOp w α τ)) σ = 0 ∨
      (ladder x b *ᵥ (fun α => wordOp w α τ)) σ = 1
    rw [ladder_apply]
    split
    · exact ih _
    · exact Or.inl rfl

theorem on_real {z : ℂ} (hz : ‖z‖ = z.re) : z = (z.re : ℂ) := by
  have hh := Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at hh
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    nlinarith

theorem diag_light_eq (hd : ∀ (X : Type) [Fintype X] (f : X ↪ Cell) (w : Word X),
    (∀ σ τ : Config X, σ ≠ τ → wordOp w σ τ = 0) → ω (relabel f w) = η (relabel f w))
    (L : ℕ) : light ω L = light η L := by
  have hl : boxLaw ω L = boxLaw η L := by
    funext σ
    simp only [boxLaw,Diag.prob,Diag.entry,sampleBox,block_apply,pull_apply,relabel_comp]
    congr 2
    funext z
    refine hd _ ((Equiv.addLeft z).toEmbedding.trans (liftSite L)) (matrixWord σ σ) ?_
    intro α β h
    rw [unit_entry,ite_eq_right]
    exact fun hu => h (hu.1.trans hu.2.symm)
  unfold light
  rw [hl]

theorem neutral_entry_eq (ht : 0 < t) (h : Minimizes t K μ ω) (k : Minimizes t K μ η)
    (he : ∀ L, light ω L = light η L) (f : X ↪ Cell) (a b : Config X)
    (hab : countBits a = countBits b) :
    Diag.entry (pull f ω) a b = Diag.entry (pull f η) a b := by
  obtain ⟨hu,hx⟩ := exact_entry ht h f a b hab
  obtain ⟨hv,hy⟩ := exact_entry ht k f a b hab
  change ω (relabel f (matrixWord a b)) = η (relabel f (matrixWord a b))
  simp only [he] at hu
  rw [on_real hx,on_real hy,tendsto_nhds_unique hu hv]

theorem neutral_eq (ht : 0 < t) (h : Minimizes t K μ ω) (k : Minimizes t K μ η)
    (he : ∀ L, light ω L = light η L) (w : Word Cell) (hw : charge w = 0) : ω w = η w := by
  obtain ⟨v,hv⟩ := local_word (F := sites w) (w := w) (Finset.Subset.refl _)
  let f := inPatch (sites w)
  have hd : diff v = 0 := by rw [← diff_relabel f v,hv]; exact hw
  have h₁ : Rep (pull f ω) := ensemble_family (h.1.1 _ _)
  have h₂ : Rep (pull f η) := ensemble_family (k.1.1 _ _)
  rw [← hv]
  change pull f ω v = pull f η v
  rw [← h₁.word,← h₂.word,moment,moment]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h0 : wordOp v a b = 0
  · rw [h0,zero_mul,zero_mul]
  exact congrArg (_ * ·) (neutral_entry_eq ht h k he f a b (weight_neutral v hd a b h0))

theorem neutral_norm_of (h : Local ω)
    (hs : ∀ {X : Type} [Fintype X] (f : X ↪ Cell) (a b : Config X), countBits a = countBits b →
      ‖ω (relabel f (matrixWord a b))‖ = (ω (relabel f (matrixWord a b))).re) (w : Word Cell) (hw : charge w = 0) :
    ‖ω w‖ = (ω w).re := by
  obtain ⟨v,hv⟩ := local_word (F := sites w) (w := w) (Finset.Subset.refl _)
  let f := inPatch (sites w)
  have hd : diff v = 0 := by rw [← diff_relabel f v,hv]; exact hw
  have h₁ : Rep (pull f ω) := ensemble_family (h _ _)
  rw [← hv]
  change ‖pull f ω v‖ = (pull f ω v).re
  refine le_antisymm ?_ (Complex.re_le_norm _)
  rw [← h₁.word,moment,Complex.re_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Complex.re_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun b _ => ?_)
  rcases word_binary v a b with h0|h1
  · simp [h0]
  rw [h1,one_mul]
  exact (hs f a b (weight_neutral v hd a b (h1 ▸ one_ne_zero))).le

theorem neutral_norm (ht : 0 < t) (h : Minimizes t K μ ω) (w : Word Cell) (hw : charge w = 0) :
    ‖ω w‖ = (ω w).re :=
  neutral_norm_of h.1.1 (fun f a b hab => (exact_entry ht h f a b hab).2) w hw

end Switch

end XY.Square
