module

public import XXZ.Marginal

/-!
# Weighted exchange matrix elements and restriction to smaller cylinders
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Diag

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {m : Table X} {x y : X}

def coeff (m : Table X) (x y : X) (σ : Config X) : ℝ :=
  if σ x = σ y then 0 else (entry m σ (flip x y σ)).re

def weighted (m : Table X) (x y : X) (F : Config X → ℝ) : ℝ := ∑ σ, F σ * coeff m x y σ

def weightedOp (x y : X) (F : Config X → ℝ) : Op X :=
  op F * (hop x y + (hop x y)ᴴ)

theorem weighted_add (m : Table X) (x y : X) (F G : Config X → ℝ) :
    weighted m x y (fun σ => F σ + G σ) = weighted m x y F + weighted m x y G := by
  simp [weighted,add_mul,Finset.sum_add_distrib]

theorem weighted_sub (m : Table X) (x y : X) (F G : Config X → ℝ) :
    weighted m x y (fun σ => F σ - G σ) = weighted m x y F - weighted m x y G := by
  simp [weighted,sub_mul,Finset.sum_sub_distrib]

theorem weighted_const (h : Rep m) (hne : x ≠ y) (c : ℝ) :
    weighted m x y (fun _ => c) = c * (2 * pair m x y) := by
  rw [weighted,← Finset.mul_sum,edge_identity h hne]; rfl

theorem weighted_moment (h : Rep m) (hne : x ≠ y) (F : Config X → ℝ) :
    weighted m x y F = (moment m (weightedOp x y F)).re := by
  obtain ⟨ψ,rfl⟩ := h
  rw [moment_family,Complex.re_sum]
  have hp (i) : (ev (ψ i) (weightedOp x y F)).re =
      ∑ σ, F σ * (if σ x = σ y then 0 else (conj (ψ i σ) * ψ i (flip x y σ)).re) := by
    rw [ev,Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [weightedOp,← Matrix.mulVec_mulVec,op,Matrix.mulVec_diagonal,exchange_action hne]
    split
    · simp
    · rw [mul_left_comm,Complex.re_ofReal_mul]
      rfl
  simp only [hp,weighted,coeff,entry_family,Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split <;> simp [Finset.mul_sum]

theorem weighted_pull {n : Table Y} (h : Rep n) (f : X ↪ Y) (hne : x ≠ y) (F : Config X → ℝ) :
    weighted (pull f n) x y F = weighted n (f x) (f y) (fun σ => F (σ ∘ f)) := by
  have hopf : extendOp f (hop x y) = hop (f x) (f y) := by
    rw [← hop_word,extend_word]
    exact hop_word _ _
  unfold pull
  rw [weighted_moment (h.restrict f) hne,weighted_moment h (f.injective.ne hne)]
  rw [← h.embedded,weightedOp,extend_mul,extend_diag,extend_add,extend_adj,hopf]
  rfl

theorem support (h : Rep m) {σ : Config X} (hc : coeff m x y σ ≠ 0) :
    σ x ≠ σ y ∧ 0 < prob m σ ∧ 0 < prob m (flip x y σ) := by
  unfold coeff at hc
  split at hc
  · contradiction
  rename_i hne
  refine ⟨hne,(nonneg h σ).lt_of_ne ?_,(nonneg h _).lt_of_ne ?_⟩
  · intro hz
    exact hc (by rw [entry_zero h hz.symm,Complex.zero_re])
  · intro hz
    exact hc (by rw [entry_star h,entry_zero h hz.symm,map_zero,Complex.zero_re])

theorem weighted_congr (h : Rep m) {F G : Config X → ℝ}
    (he : ∀ σ, σ x ≠ σ y → 0 < prob m σ → 0 < prob m (flip x y σ) → F σ = G σ) :
    weighted m x y F = weighted m x y G := by
  unfold weighted
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hc : coeff m x y σ = 0
  · simp [hc]
  obtain ⟨hn,ha,hb⟩ := support h hc
  rw [he σ hn ha hb]

theorem weighted_cs {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c^2 ≤ a*b)
    (u v : ℂ) :
    2 * (c * (conj u * v).re) ≤ ‖u‖^2 * a + ‖v‖^2 * b := by
  have he := Complex.abs_re_le_norm (conj u * v)
  rw [norm_mul,RCLike.norm_conj] at he
  have hz := mul_le_mul_of_nonneg_left he (abs_nonneg c)
  have hd := mul_le_mul_of_nonneg_right hc (show 0 ≤ ‖u‖^2 * ‖v‖^2 by positivity)
  have hh := abs_le.mp (show |c*(conj u*v).re| ≤ |c| * (‖u‖*‖v‖) by rwa [abs_mul])
  have ht : 2 * (|c| * (‖u‖*‖v‖)) ≤ ‖u‖^2*a + ‖v‖^2*b := by
    by_contra! hh
    have h2 := pow_lt_pow_left₀ hh (by positivity) (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow,mul_pow (|c|),sq_abs] at h2
    nlinarith only [h2,hd,sq_nonneg (‖u‖^2*a-‖v‖^2*b)]
  linarith only [ht,hh.2]

omit [DecidableEq X] in
theorem entry_weighted (h : Rep m) (σ τ : Config X) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c^2 ≤ a*b) :
    2*(c*(entry m σ τ).re) ≤ prob m σ*a + prob m τ*b := by
  obtain ⟨ψ,rfl⟩ := h
  simp only [entry_family,Complex.re_sum,prob_family,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => weighted_cs ha hb hc _ _

theorem weighted_le (h : Rep m) (F A : Config X → ℝ)
    (ha : ∀ σ, 0 ≤ A σ)
    (hb : ∀ σ, σ x ≠ σ y → 0 < prob m σ → 0 < prob m (flip x y σ) →
      (F σ)^2 ≤ A σ * A (flip x y σ)) :
    weighted m x y F ≤ mean m A := by
  let a := fun σ => prob m σ * A σ
  have hn (σ) : 0 ≤ a σ := mul_nonneg (nonneg h _) (ha σ)
  have he (σ) : 2*(F σ * coeff m x y σ) ≤ a σ + a (flip x y σ) := by
    by_cases hc : coeff m x y σ = 0
    · rw [hc,mul_zero,mul_zero]
      exact add_nonneg (hn _) (hn _)
    obtain ⟨hd,hp,hq⟩ := support h hc
    rw [coeff,ite_eq_right hd]
    exact entry_weighted h _ _ (ha _) (ha _) (hb σ hd hp hq)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun σ _ => he σ
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Equiv.sum_comp (flip x y) a,← two_mul] at hs
  exact le_of_mul_le_mul_left hs (by norm_num : (0:ℝ) < 2)

end Diag
end XY.Square
