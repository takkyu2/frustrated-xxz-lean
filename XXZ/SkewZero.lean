module

public import XXZ.Coord

/-!
# Angular alignment kills the skew one-site operator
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

variable {a : Series t K μ η} {F : ℕ → Spot}
variable {ι : Type} [Fintype ι] {u : κ → Waves a} {r : ℝ}


omit [Fintype X] in
theorem plain_im {v : Wave X} (h : Upper.Plain v) (σ : Config X) : (v σ).im = 0 := by
  have hh := congrArg Complex.im (h σ)
  rw [Complex.conj_im] at hh
  linarith

theorem skew_estimate (v : ι → Wave X) (j k : ι) (h : Upper.Plain (v j)) (x : X) :
    |(br (skewY x *ᵥ v j) (v k)).re| ≤ 2*∑ σ, fault (family v) σ (flipPerm x σ) := by
  have hh : (br (skewY x *ᵥ v j) (v k)).re =
      (br (v k) (ladder x false *ᵥ v j)).re - (br (v j) (ladder x false *ᵥ v k)).re := by
    rw [skewY,sub_mulVec,sub_br,Complex.sub_re,br_re_flip (ladder x false *ᵥ v j),
      br_adj,ladder_adj,Bool.not_true]
  rw [hh,move_ladder,move_ladder,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
  split
  · simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,plain_im h,neg_zero,zero_mul,
      mul_zero,sub_zero]
    exact wedge v j k σ (flipPerm x σ)
  rw [sub_self,abs_zero]
  exact mul_nonneg (by norm_num) (fault_nn ..)

theorem entries_plain (a : Series t K μ η) (u : κ → Waves a) (r : ℝ) (i : ℕ) :
    Upper.Plain (entries a u r i none) := by
  intro σ
  change conj ((reserve a u r i:ℂ) * (a.p i).v σ) = _
  rw [map_mul,Complex.conj_ofReal,(a.p i).real σ]
  rfl

theorem entries_cross (a : Series t K μ η) (u : κ → Waves a) (r : ℝ) (i : ℕ)
    (A : Op (Site (a.p i).L)) (j : κ) :
    (br (A *ᵥ entries a u r i none) (entries a u r i (some j))).re =
      reserve a u r i * r * (br (A *ᵥ (a.p i).v) (u j i)).re := by
  change (br (A *ᵥ ((reserve a u r i:ℂ) • (a.p i).v)) ((r:ℂ) • u j i)).re = _
  rw [mulVec_smul,smul_br,br_smul,Complex.conj_ofReal,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,mul_assoc]

theorem small_budget_exists (κ : Type) [Fintype κ] (C : ℝ) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ budget κ C r ≤ ε := by
  have hb : Continuous (budget κ C) := by unfold budget; fun_prop
  have hx := hb.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have hv : budget κ C 0 < ε := by simpa [budget]
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,h⟩ := (hh.and (hx.eventually (ge_mem_nhds hv))).exists
  exact ⟨r,hr,h⟩

theorem Bundle.skew (hu : Bundle a u C) (ht : 0 < t) (hc : condensate η = z^2)
    (hz : (amplitude η).re = z) (hp : 0 < z) (j : κ) (x : Cell) :
    Tendsto (fun i => (br (skewY (project (a.p i).L x) *ᵥ (a.p i).v) (u j i)).re) atTop (𝓝 0) := by
  obtain ⟨r,hr,hb⟩ := small_budget_exists κ C (by norm_num : (0:ℝ) < 1/2)
  have h := hu.smooth ht hc hz hp (hb.trans (by norm_num))
  have he := ((h.flip x).const_mul 2).const_mul ((1/2*r)⁻¹)
  rw [mul_zero,mul_zero] at he
  refine squeeze_zero_norm (fun i => ?_) he
  rw [Real.norm_eq_abs,le_inv_mul_iff₀ (by positivity : 0 < 1/2*r)]
  have hk := skew_estimate (entries a u r i) none (some j) (entries_plain a u r i) (project (a.p i).L x)
  rw [entries_cross,abs_mul,abs_of_nonneg (mul_nonneg (show 0 ≤ reserve a u r i from sqrt_nonneg _) hr.le)] at hk
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hu.reserve_lb hb i) hr.le) (abs_nonneg _)).trans hk

theorem Bundle.skew_at (hu : Bundle a u C) (ht : 0 < t) (hc : condensate η = z^2)
    (hz : (amplitude η).re = z) (hp : 0 < z) (j : κ) (x : Cell) :
    Tendsto (fun i => (br (located (a.p i) (Pulse.exciter false x) 0) (u j i)).re)
      atTop (𝓝 0) := by
  simpa only [located,act,Pulse.exciter,Bool.false_eq_true,↓reduceIte,
    Pi.sub_apply,Pulse.letter,shiftMap,project_zero,zero_add,skewY] using hu.skew ht hc hz hp j x


end XY.Square.Selection
