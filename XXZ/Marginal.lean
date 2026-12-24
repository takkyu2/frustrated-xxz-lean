module

public import XXZ.Charts

/-!
# Local occupation marginals, hard-square support and changes of window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Diag

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {m : Table X} {ω : State}

def entry (m : Table X) (σ τ : Config X) : ℂ := m (matrixWord σ τ)
def prob (m : Table X) (σ : Config X) : ℝ := (entry m σ σ).re
def mean (m : Table X) (F : Config X → ℝ) : ℝ := ∑ σ, prob m σ * F σ

theorem entry_pure (ψ : Wave X) (σ τ : Config X) :
    entry (pureMoments ψ) σ τ = conj (ψ σ) * ψ τ := by
  simp [entry,pureMoments,ev,unit_action,mul_ite]

theorem prob_pure (ψ : Wave X) (σ : Config X) : prob (pureMoments ψ) σ = ‖ψ σ‖^2 := by
  rw [prob,entry_pure,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

theorem prob_family (ψ : ι → Wave X) (σ : Config X) :
    prob (family ψ) σ = ∑ i, ‖ψ i σ‖^2 := by
  simp only [← prob_pure,prob,entry,family,Finset.sum_apply,Complex.re_sum]

theorem nonneg (h : Rep m) (σ : Config X) : 0 ≤ prob m σ := by
  obtain ⟨ψ,rfl⟩ := h
  rw [prob_family]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_one (hm : m ∈ ensembles X) : ∑ σ, prob m σ = 1 := by
  have he := ensemble_empty hm
  obtain ⟨ψ,rfl⟩ := ensemble_family hm
  rw [family_empty] at he
  simp only [prob_family]
  rw [Finset.sum_comm]
  exact_mod_cast he

theorem mean_family (ψ : ι → Wave X) (F : Config X → ℝ) :
    mean (family ψ) F = ∑ i, ∑ σ, ‖ψ i σ‖^2 * F σ := by
  simp only [mean,prob_family, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem mean_le (h : Rep m) {F G : Config X → ℝ}
    (hl : ∀ σ, 0 < prob m σ → F σ ≤ G σ) : mean m F ≤ mean m G := by
  apply Finset.sum_le_sum
  intro σ _
  rcases (nonneg h σ).eq_or_lt with he|hp
  · rw [← he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hl σ hp) hp.le

theorem mean_const (hm : m ∈ ensembles X) (r : ℝ) : mean m (fun _ => r) = r := by
  rw [mean,← Finset.sum_mul,mass_one hm,one_mul]

theorem mean_sub (m : Table X) (F G : Config X → ℝ) :
    mean m (fun σ => F σ-G σ) = mean m F-mean m G := by
  simp [mean,mul_sub,Finset.sum_sub_distrib]

theorem mean_add (m : Table X) (F G : Config X → ℝ) :
    mean m (fun σ => F σ+G σ) = mean m F+mean m G := by
  simp [mean,mul_add,Finset.sum_add_distrib]

theorem mean_mul (m : Table X) (c : ℝ) (F : Config X → ℝ) :
    mean m (fun σ => c*F σ) = c*mean m F := by
  simp only [mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mean_sum (m : Table X) (F : ι → Config X → ℝ) :
    mean m (fun σ => ∑ i, F i σ) = ∑ i, mean m (F i) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mean_num (h : Rep m) (x : X) :
    mean m (fun σ => if σ x then 1 else 0) = pair m x x := by
  obtain ⟨ψ,rfl⟩ := h
  rw [mean_family]
  have he : pair (family ψ) x x = ∑ i, pair (pureMoments (ψ i)) x x := by
    simp only [pair,family,Finset.sum_apply,Complex.re_sum]
  simp [he,number_pair]

theorem mean_joint (h : Rep m) (x y : X) :
    mean m (fun σ => if σ x ∧ σ y then 1 else 0) = joint m x y := by
  obtain ⟨ψ,rfl⟩ := h
  rw [mean_family]
  have he : joint (family ψ) x y = ∑ i, joint (pureMoments (ψ i)) x y := by
    simp only [joint,family,Finset.sum_apply,Complex.re_sum]
  simp [he,joint_number]

theorem forced (h : Rep m) (σ : Config X) (hp : 0 < prob m σ)
    {x y : X} (he : joint m x y = 0) : ¬ (σ x ∧ σ y) := by
  rw [← mean_joint h,mean] at he
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun τ _ =>
    mul_nonneg (nonneg h τ) (show 0 ≤ if τ x ∧ τ y then (1:ℝ) else 0 by split <;> simp))).mp he
      σ (Finset.mem_univ _)
  intro hc
  simp [hc] at hh
  exact hp.ne hh.symm

def op (F : Config X → ℝ) : Op X := Matrix.diagonal fun σ => (F σ : ℂ)

theorem mean_op (h : Rep m) (F : Config X → ℝ) :
    mean m F = (moment m (op F)).re := by
  obtain ⟨ψ,rfl⟩ := h
  rw [mean_family,moment_family,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ev,Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [op,Matrix.mulVec_diagonal]
  rw [mul_left_comm,Complex.conj_mul',← Complex.ofReal_pow]
  rw [← Complex.ofReal_mul,Complex.ofReal_re,mul_comm]

theorem extend_diag (f : X ↪ Y) (F : Config X → ℝ) :
    extendOp f (op F) = op (fun σ => F (σ ∘ f)) := by
  apply ext_glue f
  intro ψ u σ
  simp [op,extend_mulVec,Matrix.mulVec_diagonal,slice]

theorem mean_pull {n : Table Y} (hn : Rep n) (f : X ↪ Y) (F : Config X → ℝ) :
    mean (pull f n) F = mean n (fun σ => F (σ ∘ f)) := by
  unfold pull
  rw [mean_op (hn.restrict f),mean_op hn,← extend_diag,hn.embedded]

theorem entry_family (ψ : ι → Wave X) (σ τ : Config X) :
    entry (family ψ) σ τ = ∑ i, conj (ψ i σ) * ψ i τ := by
  simp only [← entry_pure,entry,family,Finset.sum_apply]

theorem entry_star (h : Rep m) (σ τ : Config X) :
    entry m σ τ = conj (entry m τ σ) := by
  obtain ⟨ψ,rfl⟩ := h
  simp [entry_family,mul_comm]

theorem entry_zero (h : Rep m) {σ : Config X} (hz : prob m σ = 0) (τ : Config X) :
    entry m σ τ = 0 := by
  obtain ⟨ψ,rfl⟩ := h
  rw [prob_family] at hz
  have he (i) : ψ i σ = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (Finset.mem_univ _)
    simpa using hi
  simp [entry_family,he]

theorem entry_le (h : Rep m) (σ τ : Config X) :
    2 * (entry m σ τ).re ≤ prob m σ + prob m τ := by
  obtain ⟨ψ,rfl⟩ := h
  rw [entry_family,Complex.re_sum,prob_family,prob_family,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he := Complex.re_le_norm (conj (ψ i σ) * ψ i τ)
  rw [norm_mul,RCLike.norm_conj] at he
  nlinarith [sq_nonneg (‖ψ i σ‖ - ‖ψ i τ‖)]

variable [DecidableEq X]

def flip (x y : X) : Equiv.Perm (Config X) where
  toFun σ := σ ∘ Equiv.swap x y
  invFun σ := σ ∘ Equiv.swap x y
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

theorem edge_identity (h : Rep m) {x y : X} (hne : x ≠ y) :
    2 * pair m x y =
      ∑ σ, if σ x = σ y then 0 else (entry m σ (flip x y σ)).re := by
  obtain ⟨ψ,rfl⟩ := h
  have he : pair (family ψ) x y = ∑ i, (ev (ψ i) (hop x y)).re := by
    simp only [pair,family_apply,hop_word,Complex.re_sum]
  rw [he, Finset.mul_sum]
  have hp (i) : 2 * (ev (ψ i) (hop x y)).re =
      ∑ σ, if σ x = σ y then 0 else (conj (ψ i σ) * ψ i (flip x y σ)).re := by
    rw [two_mul]
    have hu := congrArg Complex.re (ev_add (ψ i) (hop x y) (hop x y)ᴴ)
    rw [ev_adjoint,Complex.add_re,Complex.conj_re] at hu
    rw [← hu,ev,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [exchange_action hne]
    split <;> simp [flip]
  simp only [hp,entry_family,Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split <;> simp

theorem edge_bound (h : Rep m) {x y : X} (hne : x ≠ y) (F : Config X → ℝ)
    (hf : ∀ σ, 0 ≤ F σ)
    (hb : ∀ σ, 0 < prob m σ → 0 < prob m (flip x y σ) → σ x ≠ σ y → 1 ≤ F σ) :
    2 * pair m x y ≤ mean m F := by
  rw [edge_identity h hne]
  let e := flip x y
  let a := fun σ => prob m σ * F σ
  have ha (σ) : 0 ≤ a σ := mul_nonneg (nonneg h σ) (hf _)
  have hh (σ : Config X) :
      2 * (if σ x = σ y then 0 else (entry m σ (e σ)).re) ≤ a σ + a (e σ) := by
    split
    · rw [mul_zero]; exact add_nonneg (ha _) (ha _)
    rename_i hn
    rcases (nonneg h σ).eq_or_lt with hs|hs
    · rw [entry_zero h hs.symm,Complex.zero_re,mul_zero]
      exact add_nonneg (ha _) (ha _)
    rcases (nonneg h (e σ)).eq_or_lt with ht|ht
    · rw [entry_star h,entry_zero h ht.symm,map_zero,Complex.zero_re,mul_zero]
      exact add_nonneg (ha _) (ha _)
    have he : e (e σ) = σ := by funext i; simp [e,flip]
    refine (entry_le h _ _).trans (add_le_add ?_ ?_)
    · exact le_mul_of_one_le_right hs.le (hb _ hs ht hn)
    · exact le_mul_of_one_le_right ht.le (hb _ ht (show 0 < prob m (e (e σ)) by rwa [he]) (by
        simpa [e,flip] using Ne.symm hn))
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hh σ)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Equiv.sum_comp e a,← two_mul] at ht
  exact le_of_mul_le_mul_left ht (by norm_num : (0:ℝ) < 2)

end Diag
end XY.Square
