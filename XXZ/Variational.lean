module

public import XXZ.Model
public import XY.Thermodynamics

/-!
# Interacting variational principle and periodic pressure
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

theorem exists_ground (t K μ : ℝ) (L : ℕ) : ∃ ψ, Ground t K μ L ψ := by
  obtain ⟨ψ, hψ, hmin⟩ := (unit_compact (Site L)).exists_isMinOn (unit_nonempty _)
    (Complex.continuous_re.comp (continuous_ev (hamiltonian t K μ L))).continuousOn
  exact ⟨ψ, hψ, fun _ hφ => hmin hφ⟩

theorem bulk_subseq {t K μ : ℝ} (L : ℕ → ℕ) (ψ : ∀ n, Wave (Site (L n)))
    (hL : Tendsto L atTop atTop) (h : ∀ n, Ground t K μ (L n) (ψ n)) :
    ∃ ω : State, Bulk t K μ ω ∧ ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun n => inBox (L (u n)) (ψ (u n))) atTop (𝓝 ω) := by
  obtain ⟨ω, _, u, hu, hω⟩ := bounded_compact.tendsto_subseq
    (x := fun n => inBox (L n) (ψ n)) (fun n => mem_bounded.mpr (inBox_bound (h n).1))
  exact ⟨ω, ⟨L ∘ u, fun n => ψ (u n), hL.comp hu.tendsto_atTop, fun n => h _, hω⟩, u, hu, hω⟩

theorem exists_bulk (t K μ : ℝ) : ∃ ω, Bulk t K μ ω := by
  choose ψ h using exists_ground t K μ
  obtain ⟨ω,hω,_⟩ := bulk_subseq id ψ tendsto_id h
  exact ⟨ω,hω⟩

variable {t K μ : ℝ} {L : ℕ} {ψ : Wave (Site L)} {ω : State}

theorem hamiltonian_add (t K μ : ℝ) (L : ℕ) :
    hamiltonian t K μ L = XY.hamiltonian t μ L + (K : ℂ) • interaction L := rfl

theorem densityEnergy_add (t K μ : ℝ) (ω : State) :
    densityEnergy t K μ ω = XY.densityEnergy t μ ω + K * pairs ω := rfl

theorem continuous_pairs : Continuous pairs := by unfold pairs joint; fun_prop

theorem continuous_densityEnergy (t K μ : ℝ) : Continuous (densityEnergy t K μ) :=
  (XY.continuous_densityEnergy t μ).add (continuous_const.mul continuous_pairs)

theorem joint_word {X : Type} [Fintype X] (x y : X) :
    wordOp [(x,true),(x,false),(y,true),(y,false)] = hop x x * hop y y := by
  simp [hop, Matrix.mul_assoc]

theorem joint_pure {X : Type} [Fintype X] (ψ : Wave X) (x y : X) :
    joint (pureMoments ψ) x y = (ev ψ (hop x x * hop y y)).re := by
  rw [joint, pureMoments, joint_word]

def countPairs (L : ℕ) (m : Word (Site L) → ℂ) : ℝ :=
  ∑ x, ∑ a, joint m x (x + project L (step a))

def total (t K μ : ℝ) (L : ℕ) (m : Word (Site L) → ℂ) : ℝ :=
  XY.total t μ L m + K * countPairs L m

theorem energy_add (t K μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) :
    energy t K μ L ψ = XY.energy t μ L ψ + K * countPairs L (pureMoments ψ) := by
  simp only [energy, hamiltonian_add, ev_add, ev_smul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, XY.energy,
    countPairs, joint_pure, interaction, ev_sum, Complex.re_sum, densityBond]

theorem total_pure (t K μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) :
    total t K μ L (pureMoments ψ) = energy t K μ L ψ := by
  rw [energy_add, total, XY.total_pure]

theorem joint_averaged (L : ℕ) (ψ : Wave (Site L)) (y : Cell) :
    joint (averaged L ψ) 0 y =
      (∑ x, joint (pureMoments ψ) x (x + project L y)) / volume L := by
  simp only [joint, averaged_eq, relabel_cons, relabel_nil, shiftMap, project_zero, add_zero,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum, div_eq_inv_mul]

theorem pairs_averaged (L : ℕ) (ψ : Wave (Site L)) :
    pairs (averaged L ψ) = countPairs L (pureMoments ψ) / volume L := by
  simp only [pairs, joint_averaged, ← Finset.sum_div, countPairs]
  rw [Finset.sum_comm (s := Finset.univ (α := Bool))]

theorem averaged_energy (t K μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) :
    densityEnergy t K μ (averaged L ψ) = energy t K μ L ψ / volume L := by
  rw [densityEnergy_add, XY.averaged_energy, pairs_averaged, energy_add, add_div, mul_div_assoc]

theorem Ground.pressure (h : Ground t K μ L ψ) :
    boxPressure t K μ L = -energy t K μ L ψ / volume L := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨ψ, h.1, rfl⟩, ?_⟩
  rintro _ ⟨φ,hφ,rfl⟩
  exact div_le_div_of_nonneg_right (neg_le_neg (h.2 φ hφ)) (volume_pos L).le

theorem Ground.averaged_energy (h : Ground t K μ L ψ) :
    densityEnergy t K μ (averaged L ψ) = -boxPressure t K μ L := by
  rw [h.pressure, XY.Square.averaged_energy, neg_div, neg_neg]

theorem Minimizes.pressure (h : Minimizes t K μ ω) : densityEnergy t K μ ω = -XY.Square.pressure t K μ := by
  symm
  rw [neg_eq_iff_eq_neg]
  apply IsGreatest.csSup_eq
  refine ⟨⟨ω,h.1,rfl⟩,?_⟩
  rintro _ ⟨η,hη,rfl⟩
  exact neg_le_neg (h.2 _ hη)

theorem total_convex (t K μ : ℝ) (L : ℕ) (m n : Word (Site L) → ℂ) (a b : ℝ) :
    total t K μ L (a • m + b • n) = a * total t K μ L m + b * total t K μ L n := by
  simp only [total, XY.total_convex, countPairs, joint, Pi.add_apply, Pi.smul_apply,
    Complex.add_re, Complex.smul_re, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem Ground.le_total (h : Ground t K μ L ψ) {m} (hm : m ∈ ensembles (Site L)) :
    energy t K μ L ψ ≤ total t K μ L m := by
  refine ensemble_induction hm (fun n => energy t K μ L ψ ≤ total t K μ L n)
    (isClosed_le continuous_const ?_) ?_ ?_
  · unfold total XY.total pair countPairs joint; fun_prop
  · intro x hx y hy a b ha hb hab
    rw [total_convex]
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
      congrArg (· * energy t K μ L ψ) hab]
  · intro φ hφ
    rw [total_pure]
    exact h.2 _ hφ

theorem ti_compact : IsCompact {η : State | TI η} := by
  apply IsSeqCompact.isCompact
  intro m hm
  obtain ⟨η,v,hη,hv,he⟩ := ti_subseq hm
  exact ⟨η,hη,v,hv,he⟩

theorem ti_exists (t K μ : ℝ) : ∃ ω, Minimizes t K μ ω := by
  obtain ⟨ω,hω⟩ := XY.ti_exists t μ
  obtain ⟨η,hη,hmin⟩ := ti_compact.exists_isMinOn ⟨ω,hω.1⟩
    (continuous_densityEnergy t K μ).continuousOn
  exact ⟨η,hη,fun _ he => hmin he⟩

theorem joint_shift (h : TI ω) (x y : Cell) : joint ω x (x + y) = joint ω 0 y := by
  have he := h.2 x [(0,true),(0,false),(y,true),(y,false)]
  simp only [relabel_cons, relabel_nil, add_zero] at he
  exact congrArg Complex.re he

theorem joint_abs (h : Local ω) (x y : Cell) : |joint ω x y| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (h.bound _)

theorem seam_joint (K : ℝ) (h : TI ω) (x : Site L) (a : Bool) :
    K * joint ω (liftSite L x) (liftSite L (x + project L (step a))) ≤
      K * joint ω 0 (step a) + if seam L x a then 2 * |K| else 0 := by
  split
  · have hb (x y : Cell) : |K * joint ω x y| ≤ |K| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg K) (joint_abs h.1 _ _)
    linarith [(abs_le.mp (hb (liftSite L x) (liftSite L (x + project L (step a))))).2,
      (abs_le.mp (hb 0 (step a))).1]
  · rename_i hn
    rw [off_seam x a hn, joint_shift h, add_zero]

theorem seam_interaction (K : ℝ) (L : ℕ) (h : TI ω) :
    K * countPairs L (fun w => ω (relabel (liftSite L) w)) ≤
      volume L * (K * pairs ω) + 4 * |K| * (L + 3 : ℝ) := by
  have hs (x : Site L) :
      K * (∑ a, joint ω (liftSite L x) (liftSite L (x + project L (step a)))) ≤
      K * pairs ω + ∑ a, (if seam L x a then 2 * |K| else 0) := by
    have he := Finset.sum_le_sum (s := Finset.univ) (fun a _ => seam_joint K h x a)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at he
    exact he
  rw [countPairs, Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ => hs x)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_comm (s := Finset.univ (α := Site L))]
  simp only [seam_sum, Fintype.sum_bool, volume]
  exact le_of_eq (by ring)

theorem seam_total (t K μ : ℝ) (L : ℕ) (h : TI ω) :
    total t K μ L (fun w => ω (relabel (liftSite L) w)) ≤
      volume L * densityEnergy t K μ ω + (8 * |t| + 4 * |K|) * (L + 3 : ℝ) := by
  rw [total, densityEnergy_add]
  exact (add_le_add (XY.seam_total t μ L h) (seam_interaction K L h)).trans_eq (by ring)

theorem Ground.comparison (hg : Ground t K μ L ψ) (h : TI ω) :
    densityEnergy t K μ (averaged L ψ) ≤ densityEnergy t K μ ω + (8 * |t| + 4 * |K|) / (L + 3 : ℝ) := by
  rw [XY.Square.averaged_energy, div_le_iff₀ (volume_pos L)]
  refine ((hg.le_total (h.1 (Site L) (liftSite L))).trans (seam_total t K μ L h)).trans ?_
  rw [volume_eq]
  have hl : (0 : ℝ) < L + 3 := by positivity
  exact le_of_eq (by field_simp)

theorem boundary_zero (t K : ℝ) :
    Tendsto (fun L : ℕ => (8 * |t| + 4 * |K|) / (L + 3 : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)

theorem averaged_minimizes {L : ℕ → ℕ} {ψ : ∀ n, Wave (Site (L n))}
    (hL : Tendsto L atTop atTop) (hψ : ∀ n, Ground t K μ (L n) (ψ n))
    (hw : Tendsto (fun n => averaged (L n) (ψ n)) atTop (𝓝 ω)) : Minimizes t K μ ω := by
  refine ⟨averaged_limit hL (fun n => (hψ n).1) hw, ?_⟩
  intro η hη
  have he := (continuous_densityEnergy t K μ).continuousAt.tendsto.comp hw
  have hv := (boundary_zero t K).comp hL
  have hp := le_of_tendsto_of_tendsto he (tendsto_const_nhds.add hv)
    (Eventually.of_forall fun n => (hψ n).comparison hη)
  simpa using hp

theorem box_pressure_limit (t K μ : ℝ) :
    Tendsto (boxPressure t K μ) atTop (𝓝 (pressure t K μ)) := by
  choose ψ hψ using exists_ground t K μ
  apply tendsto_of_subseq_tendsto
  intro L hL
  obtain ⟨ω,_,u,hu,hω⟩ := bounded_compact.tendsto_subseq
    (x := fun n => averaged (L n) (ψ (L n))) (fun n => averaged_bound (hψ _).1)
  have hm := averaged_minimizes (ψ := fun n => ψ (L (u n))) (hL.comp hu.tendsto_atTop)
    (fun n => hψ _) hω
  refine ⟨u,?_⟩
  have he := ((continuous_densityEnergy t K μ).continuousAt.tendsto.comp hω).neg
  simpa only [Function.comp_def, fun L => (hψ L).averaged_energy, hm.pressure, neg_neg] using he

end XY.Square
