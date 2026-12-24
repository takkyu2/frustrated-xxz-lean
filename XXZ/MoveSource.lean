module

public import XXZ.FitLimit

/-!
# Blending a probability law with a transposition preserves the uniform source bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {L : ℕ} {m n : Table (Site L)} {ω η : State}
  {t K μ h E δ : ℝ} {S : Finset (Word Cell)} {ψ : Wave (Site L)}

variable {p : Box t K μ} {q : Config X → ℝ}

theorem prob_mix {m n : Table X} (a b : ℝ) (σ : Config X) :
    Diag.prob (a • m + b • n) σ = a * Diag.prob m σ + b * Diag.prob n σ := by
  simp [Diag.prob,Diag.entry]

theorem bias_move (e : Equiv.Perm (Site L)) (ψ : Wave (Site L)) :
    bias L (pureMoments (move e ψ)) = bias L (pureMoments ψ) := by
  symm
  exact Fintype.sum_equiv e _ _ fun x =>
    congrArg Complex.re (move_moment e ψ [(x,false)]).symm

theorem permuted (e : Equiv.Perm (Site L)) (hm : m ∈ ensembles (Site L)) :
    ∃ n ∈ ensembles (Site L), bias L n = bias L m ∧ ∀ σ, Diag.prob n σ = Diag.prob m (σ ∘ e) := by
  have h := ensemble_empty hm
  obtain ⟨ψ,rfl⟩ := ensemble_family hm
  refine ⟨family (fun i => move e (ψ i)),family_normal _ ?_,?_,?_⟩
  · rw [family_empty] at h
    simpa only [family_empty,move_mass] using h
  · have he (v : Config (Site L) → Wave (Site L)) :
        bias L (family v) = ∑ i, bias L (pureMoments (v i)) := by
      simp only [bias,family,Finset.sum_apply,Complex.re_sum]
      rw [sum_comm]
    rw [he,he]
    simp only [bias_move]
  intro σ
  simp only [Diag.prob_family,move]

theorem bias_blend (hm : m ∈ ensembles (Site L)) (hδ : δ ∈ Set.Icc (0:ℝ) 1)
    (f : Bool ↪ Site L) :
    bias L m ≤ bias L (root (Switch.blend δ (Diag.prob m) f)) := by
  obtain ⟨n,hn,hb,hp⟩ := permuted (Equiv.swap (f false) (f true)) hm
  let u := (1-δ) • m + δ • n
  have hu : u ∈ ensembles (Site L) :=
    (show Convex ℝ (ensembles (Site L)) from convex_closedConvexHull)
      hm hn (sub_nonneg.mpr hδ.2) hδ.1 (sub_add_cancel _ _)
  have hs : Diag.prob u = Switch.blend δ (Diag.prob m) f := by
    funext σ
    rw [prob_mix,hp]
    rfl
  have he : bias L u = bias L m := by rw [bias_mix,hb]; ring
  rw [← hs,← he]
  exact sum_le_sum fun _ _ => read_root hu _

omit [Fintype X] in
theorem Small.swap_bound [DecidableEq X] {F : Config X → ℝ} (hf : Small F E)
    (x y : X) (σ : Config X) :
    |F (σ ∘ Equiv.swap x y) - F σ| ≤ 2*E := by
  let τ := Function.update σ y (σ x)
  have hh := hf x (σ ∘ Equiv.swap x y) τ (by
    intro j hj
    by_cases hy : j = y
    · simp [hy,τ]
    simp [τ,Function.update_of_ne hy,Equiv.swap_apply_of_ne_of_ne hj hy])
  have hu := hf y τ σ (fun j hj => Function.update_of_ne hj _ _)
  exact (abs_sub_le _ (F τ) _).trans ((add_le_add hh hu).trans_eq (two_mul _).symm)

theorem blend_price {F : Config (Site L) → ℝ} (hf : Small F E)
    (hm : m ∈ ensembles (Site L)) (hδ : δ ∈ Set.Icc (0:ℝ) 1) (f : Bool ↪ Site L) :
    Diag.mean (root (Switch.blend δ (Diag.prob m) f)) F ≤ Diag.mean m F + 2*E*δ := by
  have he : (∑ σ, Diag.prob m (swap f σ) * F σ) = Diag.mean m (fun σ => F (swap f σ)) :=
    Fintype.sum_equiv (swap f) _ _ fun σ => by dsimp only; rw [swap_twice f σ]
  have hp (σ) : F (swap f σ) ≤ F σ + 2*E := by
    have hu : |F (swap f σ) - F σ| ≤ 2*E := hf.swap_bound (f false) (f true) σ
    linarith only [(abs_le.mp hu).2]
  have hh : Diag.mean m (fun σ => F (swap f σ)) ≤ Diag.mean m F + 2*E := by
    calc
      _ ≤ Diag.mean m (fun σ => F σ + 2*E) := Diag.mean_le (ensemble_family hm)
        (fun σ _ => hp σ)
      _ = _ := by rw [Diag.mean_add,Diag.mean_const hm]
  simp only [Diag.mean,prob_root ((Switch.prob_law hm).blend hδ _),Switch.blend,add_mul,mul_assoc,
    sum_add_distrib,← Finset.mul_sum]
  rw [he]
  unfold Diag.mean at hh ⊢
  linarith only [mul_le_mul_of_nonneg_left hh hδ.1]

end XY.Square.Selection
