module

public import XXZ.SameScore
public import XXZ.Affinity

/-!
# Reconstruction of the neutral restriction of every maximally polarized state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Finset Switch

variable {X : Type} [Fintype X] {m n : Table X}

def partialScore (a : Config X) (s u : Finset X) (σ : Config X) :=
  if ∀ i ∈ s, σ i = a i then score u σ else 0

theorem partial_eq (h : ∀ s, Diag.mean m (score s) = Diag.mean n (score s))
    (a : Config X) (s u : Finset X) (hd : Disjoint s u) :
    Diag.mean m (partialScore a s u) = Diag.mean n (partialScore a s u) := by
  induction s using Finset.induction_on generalizing u with
  | empty => simpa [partialScore,Diag.mean] using h u
  | @insert i s hi ih =>
    rw [disjoint_insert_left] at hd
    have he := ih u hd.2
    have hv := ih (insert i u) (disjoint_insert_right.mpr ⟨hi,hd.2⟩)
    have hf (q : Table X) :
        3 * Diag.mean q (partialScore a (insert i s) u) =
        if a i then Diag.mean q (partialScore a s (insert i u)) - Diag.mean q (partialScore a s u)
        else 4 * Diag.mean q (partialScore a s u) - Diag.mean q (partialScore a s (insert i u)) := by
      rw [← Diag.mean_mul,← Diag.mean_mul,← Diag.mean_sub,← Diag.mean_sub]
      split <;> apply congrArg (Diag.mean q) <;> funext σ
      all_goals
        simp only [partialScore,forall_mem_insert,score_insert hd.1]
        rename_i hv
        cases hc : σ i <;> simp [hv]
        split_ifs <;> ring
    apply mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0)
    rw [hf,hf,he,hv]

theorem reconstruct (h : ∀ s, Diag.mean m (score s) = Diag.mean n (score s)) (a : Config X) :
    Diag.prob m a = Diag.prob n a := by
  have he (q : Table X) : Diag.mean q (partialScore a univ ∅) = Diag.prob q a := by
    have hv (σ : Config X) : partialScore a univ ∅ σ = if σ = a then 1 else 0 := by
      simp [partialScore,score,funext_iff]
    simp [Diag.mean,hv]
  rw [← he,← he,partial_eq h a univ ∅ (disjoint_empty_right _)]

variable {t K μ : ℝ} {ω η : State}

theorem maximal_neutral (ht : 0 < t) (hk : |K| ≤ 2*t)
    (hw : Minimizes t K μ ω) (hm : transverse ω = M t K μ)
    (hv : Minimizes t K μ η) (hn : transverse η = M t K μ)
    (w : Word Cell) (h : charge w = 0) : ω w = η w := by
  apply neutral_eq ht hw hv _ w h
  intro L
  have he : Switch.boxLaw ω L = Switch.boxLaw η L := by
    funext σ
    have hf (f : Site L ↪ Cell) : ω (relabel f (matrixWord σ σ)) = η (relabel f (matrixWord σ σ)) := by
      have hp := reconstruct (same_score ht hk hw hm hv hn f) σ
      have hu : charge (relabel f (matrixWord σ σ)) = 0 := by
        change diff _ = 0
        rw [diff_relabel,diff_matrixWord,sub_self]
      rw [on_real (neutral_norm ht hw _ hu),on_real (neutral_norm ht hv _ hu)]
      exact congrArg Complex.ofReal hp
    simp only [Switch.boxLaw,Diag.prob,Diag.entry,sampleBox,block_apply,pull_apply,relabel_comp]
    congr 2
    funext z
    exact hf ((Equiv.addLeft z).toEmbedding.trans (liftSite L))
  unfold Switch.light
  rw [he]

theorem zero_maximal (hm : M t K μ = 0) (hw : Minimizes t K μ ω) : transverse ω = M t K μ := by
  have hn : amplitude ω = 0 := norm_le_zero_iff.mp (by linarith [hw.amplitude_le_M])
  rw [transverse_eq hw.1.1,hn,Complex.zero_re,mul_zero,hm]

theorem agree_zero (ht : 0 < t) (hk : |K| ≤ 2*t) (hm : M t K μ = 0) : Agree t K μ :=
  fun _ _ hw hv => maximal_neutral ht hk hw (zero_maximal hm hw) hv (zero_maximal hm hv)

end XY.Square.Upper
