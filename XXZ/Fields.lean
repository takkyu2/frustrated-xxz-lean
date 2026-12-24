module

public import XXZ.States

/-!
# Bond constraints and the interacting saturation fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

variable {X : Type} [Fintype X] {x y : X} {t K μ s : ℝ} {ω : State} {L : ℕ}

theorem pure_joint_bounds (ψ : Wave X) (hne : x ≠ y) :
    0 ≤ joint (pureMoments ψ) x y ∧
    joint (pureMoments ψ) x y ≤ pair (pureMoments ψ) x x ∧
    pair (pureMoments ψ) x y + joint (pureMoments ψ) x y ≤
      (pair (pureMoments ψ) x x + pair (pureMoments ψ) y y)/2 := by
  rw [joint_number,number_pair,number_pair]
  refine ⟨Finset.sum_nonneg fun σ _ => by split <;> positivity,
    Finset.sum_le_sum fun σ _ => ?_, ?_⟩
  · cases σ x <;> cases σ y <;> simp
  · refine (add_le_add_left (pair_ceiling ψ x y) _).trans_eq ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro σ _
    cases hx : σ x <;> cases hy : σ y <;> simp [hx,hy,capPair,bit,hne] <;> ring

theorem ensemble_joint_bounds {m : Word X → ℂ} (hm : m ∈ ensembles X) (hne : x ≠ y) :
    0 ≤ joint m x y ∧ joint m x y ≤ pair m x x ∧
    pair m x y + joint m x y ≤ (pair m x x + pair m y y)/2 := by
  obtain ⟨ψ,rfl⟩ := ensemble_family hm
  have hj : joint (family ψ) x y = ∑ i, joint (pureMoments (ψ i)) x y := by
    simp only [joint, family, Finset.sum_apply, Complex.re_sum]
  have hp (a b : X) : pair (family ψ) a b = ∑ i, pair (pureMoments (ψ i)) a b := by
    simp only [pair, family, Finset.sum_apply, Complex.re_sum]
  have he (i) := pure_joint_bounds (ψ i) hne
  simp only [hj,hp,← Finset.sum_add_distrib, Finset.sum_div]
  exact ⟨Finset.sum_nonneg fun i _ => (he i).1,
    Finset.sum_le_sum fun i _ => (he i).2.1, Finset.sum_le_sum fun i _ => (he i).2.2⟩

theorem joint_bounds (h : TI ω) {x y : Cell} (hne : x ≠ y) :
    0 ≤ joint ω x y ∧ joint ω x y ≤ rho ω ∧ pair ω x y + joint ω x y ≤ rho ω := by
  let F : Finset Cell := {x,y}
  let f : F ↪ Cell := Function.Embedding.subtype _
  have he : 0 ≤ joint ω x y ∧ joint ω x y ≤ pair ω x x ∧
      pair ω x y + joint ω x y ≤ (pair ω x x + pair ω y y)/2 :=
    ensemble_joint_bounds (X := ↥F) (m := fun w => ω (relabel f w)) (h.1 _ f)
      (x := ⟨x,by simp [F]⟩) (y := ⟨y,by simp [F]⟩)
      (fun he => hne (congrArg (fun i : ↥F => i.val) he))
  rwa [diag_pair h,diag_pair h,add_self_div_two] at he

def coherence (ω : State) := ∑ a, pair ω 0 (step a)

theorem pairs_bounds (h : TI ω) :
    0 ≤ pairs ω ∧ pairs ω ≤ 2 * rho ω ∧ coherence ω + pairs ω ≤ 2 * rho ω := by
  have hx := joint_bounds h (step_ne false)
  have hy := joint_bounds h (step_ne true)
  simp only [coherence, pairs, Fintype.sum_bool]
  exact ⟨add_nonneg hy.1 hx.1, by linarith [hx.2.1,hy.2.1], by linarith [hx.2.2,hy.2.2]⟩

theorem energy_formula (t K μ : ℝ) (ω : State) :
    densityEnergy t K μ ω = -2*t*coherence ω - μ*rho ω + K*pairs ω := rfl

theorem pressure_cap (ht : 0 < t) (K μ : ℝ) (h : TI ω) :
    -densityEnergy t K μ ω ≤ (4*t+μ)*rho ω - (2*t+K)*pairs ω := by
  rw [energy_formula]
  linarith [mul_le_mul_of_nonneg_left (pairs_bounds h).2.2 ht.le]

theorem product_joint (hs : s ∈ Set.Icc (0:ℝ) 1) (hne : x ≠ y) :
    joint (pureMoments (productWave X s)) x y = s*s := by
  rw [joint_number]
  refine Eq.trans ?_ (marked_two x y hne true true s)
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [product_norm hs]
  cases σ x <;> cases σ y <;> simp

theorem product_energy (t K μ : ℝ) (L : ℕ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    energy t K μ L (productWave _ s) = volume L * (-4*t*s*(1-s) - μ*s + 2*K*s^2) := by
  rw [energy_add,XY.product_energy _ _ _ hs]
  simp only [countPairs,product_joint hs (neighbor_ne L _ _),Fintype.card_bool,Nat.cast_ofNat,
    Finset.sum_const, Finset.card_univ,nsmul_eq_mul,volume]
  ring

theorem box_trial (t K μ : ℝ) (L : ℕ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    4*t*s*(1-s) + μ*s - 2*K*s^2 ≤ boxPressure t K μ L := by
  obtain ⟨ψ,hψ⟩ := exists_ground t K μ L
  rw [hψ.pressure, le_div_iff₀ (volume_pos L)]
  have he := hψ.2 _ (product_mass (Site L) hs)
  rw [product_energy _ _ _ _ hs] at he
  linarith

theorem pressure_trial (t K μ : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    4*t*s*(1-s) + μ*s - 2*K*s^2 ≤ pressure t K μ :=
  ge_of_tendsto (box_pressure_limit t K μ)
    (Eventually.of_forall fun L => box_trial t K μ L hs)

theorem pressure_floor (t K μ : ℝ) : max 0 (μ-2*K) ≤ pressure t K μ := by
  apply max_le
  · simpa using pressure_trial t K μ (s := 0) (by norm_num)
  · simpa using pressure_trial t K μ (s := 1) (by norm_num)

theorem trial_lower (hμ : μ ∈ band t K) :
    ∀ {P : ℝ}, (∀ s ∈ Set.Icc (0:ℝ) 1, 4*t*s*(1-s) + μ*s - 2*K*s^2 ≤ P) →
      0 < P ∧ μ-2*K < P := by
  obtain ⟨hl,hu⟩ := hμ
  have ht : 0 < t + K/2 := by linarith
  have hm : μ - 2*K ∈ XY.band (t + K/2) := ⟨by linarith,by linarith⟩
  intro P hp
  apply XY.trial_lower ht hm
  intro s hs
  exact le_trans (by apply le_of_eq; ring) (hp _ hs)

theorem pressure_lower (hμ : μ ∈ band t K) :
    0 < pressure t K μ ∧ μ-2*K < pressure t K μ :=
  trial_lower hμ fun _ => pressure_trial t K μ

theorem empty_endpoint (ht : 0 < t) (hK : -2*t < K) (hμ : μ ≤ -4*t)
    (h : Minimizes t K μ ω) : rho ω = 0 := by
  have he := pressure_cap ht K μ h.1
  rw [h.pressure,neg_neg] at he
  have hp := (le_max_left _ _).trans (pressure_floor t K μ)
  have hq := mul_nonpos_of_nonpos_of_nonneg (by linarith : 4*t+μ ≤ 0) (rho_range h.1.1).1
  have hd : 0 < 2*t + K := by linarith
  have hb : pairs ω = 0 := le_antisymm (le_of_mul_le_mul_left (by linarith) hd) (pairs_bounds h.1).1
  have hh := h.pressure
  rw [energy_formula, hb,mul_zero,add_zero] at hh
  have hc : coherence ω = 2 * rho ω :=
    le_antisymm (by linarith [(pairs_bounds h.1).2.2]) (le_of_mul_le_mul_left (by linarith) ht)
  have hx := pair_upper h.1 0 (step false)
  have hy := pair_upper h.1 0 (step true)
  rw [coherence,Fintype.sum_bool] at hc
  exact empty_of_saturated h.1 (show pair ω 0 (step false) = rho ω by linarith)

theorem full_endpoint (ht : 0 < t) (hK : -2*t < K) (hμ : 4*K+4*t ≤ μ)
    (h : Minimizes t K μ ω) : rho ω = 1 := by
  have he := empty_endpoint ht hK (by linarith : 4*K-μ ≤ -4*t) h.holes
  rw [rho_holes h.1.1] at he
  linarith

theorem attractive (ht : 0 < t) (hK : K ≤ -2*t) (μ : ℝ) :
    pressure t K μ = max 0 (μ - 2*K) := by
  refine le_antisymm ?_ (pressure_floor _ _ _)
  obtain ⟨ω,h⟩ := ti_exists t K μ
  have he := pressure_cap ht K μ h.1
  rw [h.pressure,neg_neg] at he
  have hc := mul_le_mul_of_nonpos_left (pairs_bounds h.1).2.1 (by linarith : 2*t+K ≤ 0)
  have hr := rho_range h.1.1
  rcases le_total (μ-2*K) 0 with hn | hn
  · exact le_trans (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hr.1] :
      pressure t K μ ≤ 0) (le_max_left _ _)
  · exact le_trans (by nlinarith [mul_le_of_le_one_right hn hr.2] :
      pressure t K μ ≤ μ-2*K) (le_max_right _ _)

theorem interior_density (ht : 0 < t) (hμ : μ ∈ band t K) (h : Minimizes t K μ ω) :
    0 < rho ω ∧ rho ω < 1 ∧ 0 < minority ω := by
  have hK : 0 < 2*t + K := by obtain ⟨hl,hu⟩ := hμ; linarith
  have he (w : State) (v : ℝ) (hw : Minimizes t K v w) (hp : 0 < pressure t K v) :
      0 < rho w := by
    have hb := pressure_cap ht K v hw.1
    rw [hw.pressure,neg_neg] at hb
    exact lt_of_le_of_ne (rho_range hw.1.1).1 fun hn => by
      rw [← hn,mul_zero] at hb
      linarith [mul_nonneg hK.le (pairs_bounds hw.1).1]
  have hp := pressure_lower hμ
  have hx := he _ _ h hp.1
  have hy := he _ _ h.holes (by rw [pressure_holes]; linarith)
  rw [rho_holes h.1.1] at hy
  exact ⟨hx,by linarith,lt_min hx hy⟩

end XY.Square
