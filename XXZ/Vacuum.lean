module

public import XXZ.Fields

/-!
# Uniqueness, cooling and absence of order at and beyond both saturation fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

variable {X : Type} [Fintype X] {t K μ : ℝ} {ω η : State}

def vacant (X : Type) : Config X := fun _ => false

theorem supported_ev (ψ : Wave X) (σ : Config X) (hs : ∀ τ, τ ≠ σ → ψ τ = 0) (A : Op X) :
    ev ψ A = (mass ψ : ℂ) * A σ σ := by
  have he : (A *ᵥ ψ) σ = A σ σ * ψ σ := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single σ]
    · intro τ _ hn
      rw [hs _ hn,mul_zero]
    · simp
  have hm : mass ψ = ‖ψ σ‖^2 := by
    rw [mass,Finset.sum_eq_single σ]
    · intro τ _ hn
      rw [hs _ hn,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    · simp
  rw [ev, Finset.sum_eq_single σ]
  · rw [he, hm, mul_comm (A σ σ), ← mul_assoc, Complex.conj_mul',
      Complex.ofReal_pow]
  · intro τ _ hn
    rw [hs _ hn,map_zero,zero_mul]
  · simp

theorem empty_ensemble {m : Table X} (hm : m ∈ ensembles X)
    (he : ∀ x, pair m x x = 0) (w : Word X) : m w = wordOp w (vacant X) (vacant X) := by
  obtain ⟨ψ,rfl⟩ := ensemble_family hm
  have hs (i : Config X) (τ : Config X) (hn : τ ≠ vacant X) : ψ i τ = 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    have ht : τ x = true := by simpa [vacant] using hx
    have hu : (∑ j, pair (pureMoments (ψ j)) x x) = 0 := by
      simpa only [family,pair,Finset.sum_apply,Complex.re_sum] using he x
    simp only [number_pair] at hu
    have hp (j : Config X) (σ : Config X) : 0 ≤ if σ x then ‖ψ j σ‖^2 else 0 := by
      split <;> positivity
    have hv := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Finset.sum_nonneg fun σ _ => hp j σ)).mp hu i (Finset.mem_univ i)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun σ _ => hp i σ)).mp hv τ (Finset.mem_univ τ)
    simpa [ht] using hz
  have hu := ensemble_empty hm
  rw [family_empty] at hu
  simp only [family_apply,fun i => supported_ev (ψ i) (vacant X) (hs i),
    ← Finset.sum_mul, ← Complex.ofReal_sum,hu,one_mul]

theorem empty_moment (h : TI ω) (he : rho ω = 0) (f : X ↪ Cell) (w : Word X) :
    ω (relabel f w) = wordOp w (vacant X) (vacant X) :=
  empty_ensemble (h.1 _ f) (fun x => (diag_pair h (f x)).trans he) w

theorem empty_unique (h : TI ω) (he : rho ω = 0) (k : TI η) (ke : rho η = 0) : ω = η := by
  funext w
  obtain ⟨v,hv⟩ := local_word (F := sites w) (w := w) (Finset.Subset.refl _)
  rw [← hv,empty_moment h he,empty_moment k ke]

theorem full_unique (h : TI ω) (he : rho ω = 1) (k : TI η) (ke : rho η = 1) : ω = η := by
  have hv := empty_unique h.holes (by rw [rho_holes h.1,he,sub_self])
    k.holes (by rw [rho_holes k.1,ke,sub_self])
  simpa only [holes_twice] using congrArg holes hv

theorem empty_corr (h : TI ω) (he : rho ω = 0) (x y : Cell) :
    corr ω x y = 0 := by
  let F : Finset Cell := {x,y}
  let i : F := ⟨x, by simp [F]⟩
  let j : F := ⟨y, by simp [F]⟩
  have hv := empty_moment h he (inPatch F) [(i,true),(j,false)]
  change corr ω x y = _ at hv
  rw [hv,hop_word]
  simp [hop,Matrix.mul_apply,ladder,vacant]

theorem full_corr (h : TI ω) (he : rho ω = 1) {x y : Cell} (hne : x ≠ y) :
    corr ω x y = 0 := by
  let F : Finset Cell := {x,y}
  let i : F := ⟨x, by simp [F]⟩
  let j : F := ⟨y, by simp [F]⟩
  have hij : i ≠ j := fun h => hne (congrArg (fun k : ↥F => k.val) h)
  have hv := empty_moment h.holes (by rw [rho_holes h.1,he,sub_self])
    (inPatch F) [(i,false),(j,true)]
  change corr ω x y = _ at hv
  rw [hv,wordOp_cons,wordOp_cons,wordOp_nil,mul_one,ladder_commute hij]
  simp [Matrix.mul_apply,ladder,vacant]

theorem saturated (ht : 0 < t) (hK : -2*t < K) (hμ : μ ∉ band t K) :
    (∀ ω η, Minimizes t K μ ω → Minimizes t K μ η → ω = η) ∧
    (∀ ω, Minimizes t K μ ω → ∀ x y, x ≠ y → corr ω x y = 0) := by
  rw [band, Set.mem_Ioo,not_and_or,not_lt,not_lt] at hμ
  rcases hμ with hv | hf
  · exact ⟨fun _ _ h k => empty_unique h.1 (empty_endpoint ht hK hv h)
      k.1 (empty_endpoint ht hK hv k),
      fun _ h x y _ => empty_corr h.1 (empty_endpoint ht hK hv h) x y⟩
  · exact ⟨fun _ _ h k => full_unique h.1 (full_endpoint ht hK hf h)
      k.1 (full_endpoint ht hK hf k),
      fun _ h _ _ hn => full_corr h.1 (full_endpoint ht hK hf h) hn⟩

theorem saturated_agree (ht : 0 < t) (hK : -2*t < K) (hμ : μ ∉ band t K) :
    Agree t K μ := fun _ _ h k w _ => congrFun ((saturated ht hK hμ).1 _ _ h k) w

theorem saturated_M (ht : 0 < t) (hK : -2*t < K) (hμ : μ ∉ band t K) :
    M t K μ = 0 := by
  obtain ⟨ω,h,he,_⟩ := M_attained t K μ
  obtain ⟨η,k,hs⟩ := symmetric_exists t K μ
  rw [← he,(saturated ht hK hμ).1 _ _ h.1 k, transverse_eq k.1.1,amplitude,hs _ (by decide)]
  simp

theorem saturated_limit (ht : 0 < t) (hK : -2*t < K) (hμ : μ ∉ band t K)
    (h : Minimizes t K μ ω) : Tendsto (corr ω 0) cofinite (𝓝 0) := by
  apply (tendsto_const_nhds (x := (0:ℂ))).congr'
  filter_upwards [show ∀ᶠ x : Cell in cofinite, x ≠ 0 from
    (Set.finite_singleton (0:Cell)).compl_mem_cofinite] with x hx
  exact ((saturated ht hK hμ).2 _ h _ _ (Ne.symm hx)).symm

end XY.Square
