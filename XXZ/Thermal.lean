module

public import XXZ.Perron
public import XY.Gibbs

/-!
# Symmetries, energy error and cooling of the grand-canonical trace
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

theorem comm_num (t K μ : ℝ) (L : ℕ) :
    Commute (numOp (Site L)) (hamiltonian t K μ L) := by
  rw [hamiltonian_add]
  apply Commute.add_right
  · apply Commute.sum_right
    intro x _
    apply Commute.sub_right _ ((comm_num_hop x x).smul_right _)
    apply Commute.smul_right
    apply Commute.sum_right
    intro a _
    rw [bond, hop_adj]
    exact (comm_num_hop _ _).add_right (comm_num_hop _ _)
  · apply Commute.smul_right
    apply Commute.sum_right
    intro x _
    apply Commute.sum_right
    intro a _
    exact (comm_num_hop x x).mul_right (comm_num_hop _ _)

theorem num_thermal (t K μ β : ℝ) (L : ℕ) :
    Commute (numOp (Site L)) (NormedSpace.exp ((-(β : ℂ)) • hamiltonian t K μ L)) :=
  ((comm_num t K μ L).smul_right _).exp_right

theorem gibbs_symmetric (t K μ β : ℝ) (L : ℕ) : Symmetric (gibbs t K μ β L) := by
  intro w hw
  rw [gibbs, charged_zero (num_thermal t K μ β L) _ (by rw [diff_relabel]; exact hw), zero_div]

theorem translate_densityBond (L : ℕ) (u x : Site L) (a : Bool) :
    SemiconjBy (transfer (Equiv.addLeft u)) (densityBond L x a) (densityBond L (u + x) a) := by
  simp only [densityBond, add_assoc]
  exact (transfer_hop (Equiv.addLeft u) x x).mul_right
    (transfer_hop (Equiv.addLeft u) (x + project L (step a)) (x + project L (step a)))

theorem comm_translate (t K μ : ℝ) (L : ℕ) (u : Site L) :
    Commute (transfer (Equiv.addLeft u)) (hamiltonian t K μ L) := by
  rw [hamiltonian_add]
  apply (XY.comm_translate t μ L u).add_right
  apply Commute.smul_right
  unfold Commute SemiconjBy interaction
  simp only [Finset.mul_sum, Finset.sum_mul, fun x a => (translate_densityBond L u x a).eq]
  exact Equiv.sum_comp (Equiv.addLeft u) (fun x => ∑ a, densityBond L x a * transfer (Equiv.addLeft u))

def thermalOp (t K μ β : ℝ) (L : ℕ) :=
  NormedSpace.exp ((-(β : ℂ)) • hamiltonian t K μ L)

def thermalMoments (t K μ β : ℝ) (L : ℕ) (w : Word (Site L)) :=
  (thermalOp t K μ β L * wordOp w).trace / (thermalOp t K μ β L).trace

theorem thermal_shift (t K μ β : ℝ) (L : ℕ) (u : Site L) (w : Word (Site L)) :
    thermalMoments t K μ β L (relabel (Equiv.addLeft u) w) = thermalMoments t K μ β L w := by
  unfold thermalMoments
  rw [trace_transfer (show Commute (transfer (Equiv.addLeft u)) (thermalOp t K μ β L) from
    ((comm_translate t K μ L u).smul_right _).exp_right)]

theorem gibbs_invariant (t K μ β : ℝ) (L : ℕ) : Invariant (gibbs t K μ β L) := by
  intro x w
  change thermalMoments t K μ β L (relabel (project L) (relabel (x + ·) w)) =
    thermalMoments t K μ β L (relabel (project L) w)
  rw [← thermal_shift t K μ β L (project L x) (relabel (project L) w), relabel_comp, relabel_comp]
  simp [Function.comp_def]

section Boltzmann

theorem ground_min_mode {t K μ : ℝ} {L : ℕ} {ψ : Wave (Site L)} (h : Ground t K μ L ψ) :
    (∀ i, energy t K μ L ψ ≤ (hamiltonian_hermitian t K μ L).eigenvalues i) ∧
    ∃ i, (hamiltonian_hermitian t K μ L).eigenvalues i = energy t K μ L ψ := by
  let a := hamiltonian_hermitian t K μ L
  constructor
  · intro i
    rw [← mode_energy]
    exact h.2 _ (mode_unit a i)
  by_contra! hn
  let f := fun i => ((a.eigenvalues i - energy t K μ L ψ : ℝ) : ℂ)
  have hf (i) : f i ≠ 0 := by
    unfold f a
    exact_mod_cast sub_ne_zero.mpr (hn i)
  have he : resolve a f *ᵥ ψ = 0 := by
    rw [show resolve a f = shifted t K μ (energy t K μ L ψ) L from (resolve_shift a _).symm,
      shifted, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    exact h.eigen
  have hp : ψ = 0 := by
    have hv := congrArg ((resolve a (fun i => (f i)⁻¹)).mulVec) he
    rw [Matrix.mulVec_mulVec, resolve_mul, Matrix.mulVec_zero] at hv
    simpa only [fun i => inv_mul_cancel₀ (hf i), resolve_one, Matrix.one_mulVec] using hv
  have := h.1
  simp [hp,mass] at this

end Boltzmann

section Thermal

variable {t K μ β : ℝ} {L : ℕ} {ψ : Wave (Site L)}

def level (t K μ : ℝ) (L : ℕ) := (hamiltonian_hermitian t K μ L).eigenvalues

def eigenwave (t K μ : ℝ) (L : ℕ) := mode (hamiltonian_hermitian t K μ L)

theorem eigenwave_unit (t K μ : ℝ) (L : ℕ) (i) : mass (eigenwave t K μ L i) = 1 :=
  mode_unit _ i

theorem eigenwave_energy (t K μ : ℝ) (L : ℕ) (i) :
    energy t K μ L (eigenwave t K μ L i) = level t K μ L i := mode_energy _ i

theorem gibbs_mix (t K μ β : ℝ) (L : ℕ) :
    gibbs t K μ β L =
      ∑ i, weight (level t K μ L) β i • averaged L (eigenwave t K μ L i) := by
  funext w
  have hs (x : Site L) : gibbs t K μ β L w =
      ∑ i, weight (level t K μ L) β i •
        pureMoments (eigenwave t K μ L i) (relabel (shiftMap L x) w) := by
    have he := thermal_shift t K μ β L x (relabel (project L) w)
    rw [relabel_comp] at he
    exact he.symm.trans (gibbs_expansion (hamiltonian_hermitian t K μ L) β
      (wordOp (relabel (shiftMap L x) w)))
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, averaged, Finset.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _x : Site L, (volume L)⁻¹ • gibbs t K μ β L w := by
      rw [← Finset.sum_smul, sum_weight, one_smul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hs x, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem pairs_mix {ι : Type} [Fintype ι] (p : ι → ℝ) (m : ι → State) :
    pairs (∑ i, p i • m i) = ∑ i, p i * pairs (m i) := by
  simp only [pairs, joint, Finset.sum_apply, Pi.smul_apply, Complex.re_sum,
    Complex.smul_re, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem densityEnergy_mix {ι : Type} [Fintype ι] (t K μ : ℝ) (p : ι → ℝ) (m : ι → State) :
    densityEnergy t K μ (∑ i, p i • m i) = ∑ i, p i * densityEnergy t K μ (m i) := by
  simp only [densityEnergy_add, XY.densityEnergy_mix, pairs_mix, mul_add, Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => mul_left_comm K (p i) (pairs (m i)))

theorem gibbs_bounded (t K μ β : ℝ) (L : ℕ) : gibbs t K μ β L ∈ bounded := by
  rw [gibbs_mix]
  have hc : Convex ℝ bounded := convex_pi (fun _ _ => convex_closedBall _ _)
  exact hc.sum_mem (fun i _ => (weight_pos _ _ i).le) (weight_sum _ _)
    (fun i _ => averaged_bound (eigenwave_unit _ _ _ _ i))

theorem gibbs_restrict {X : Type} [Fintype X] (f : X ↪ Cell)
    (hf : Function.Injective (project L ∘ f)) :
    (fun w => gibbs t K μ β L (relabel f w)) ∈ ensembles X := by
  rw [gibbs_mix]
  have he : (fun w => (∑ i, weight (level t K μ L) β i • averaged L
      (eigenwave t K μ L i)) (relabel f w)) =
      ∑ i, weight (level t K μ L) β i • (fun w => averaged L (eigenwave t K μ L i) (relabel f w)) := by
    funext w
    simp [Finset.sum_apply]
  rw [he]
  apply convex_closedConvexHull.sum_mem (fun i _ => (weight_pos _ _ i).le) (weight_sum _ _)
  intro i _
  exact averaged_restrict f (eigenwave_unit t K μ L i) hf

theorem gibbs_energy (t K μ β : ℝ) (L : ℕ) :
    densityEnergy t K μ (gibbs t K μ β L) =
    (∑ i, weight (level t K μ L) β i * level t K μ L i) / volume L := by
  rw [gibbs_mix, densityEnergy_mix]
  simp only [averaged_energy, eigenwave_energy, ← mul_div_assoc, ← Finset.sum_div]

theorem thermal_energy_bounds (t K μ : ℝ) (L : ℕ) (hβ : 0 < β) :
    -boxPressure t K μ L ≤ densityEnergy t K μ (gibbs t K μ β L) ∧
    densityEnergy t K μ (gibbs t K μ β L) ≤ -boxPressure t K μ L + 1/β := by
  obtain ⟨ψ,hψ⟩ := exists_ground t K μ L
  let p := weight (level t K μ L) β
  let c := energy t K μ L ψ
  have hp : ∑ i, p i * c = c := by rw [← Finset.sum_mul, weight_sum, one_mul]
  obtain ⟨hmin,he⟩ := ground_min_mode hψ
  have hb := thermal_excess (E := level t K μ L) (c := c) (v := volume L)
    hβ (card_configs (Site L)) he
  simp only [mul_sub, Finset.sum_sub_distrib] at hb
  rw [gibbs_energy, hψ.pressure, neg_div, neg_neg]
  constructor
  · apply div_le_div_of_nonneg_right _ (volume_pos _).le
    change c ≤ ∑ i, p i * level t K μ L i
    exact hp.symm.le.trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hmin i) (weight_pos _ _ i).le)
  · rw [div_le_iff₀ (volume_pos L), add_mul, div_mul_cancel₀ _ (volume_pos L).ne',
      div_mul_eq_mul_div, one_mul]
    change (∑ i, p i * level t K μ L i) ≤ c + volume L / β
    change (∑ i, p i * level t K μ L i) - (∑ i, p i * c) ≤ volume L / β at hb
    linarith

/-- The normalized spectral projection includes every vector in an
orthonormal basis of the bottom eigenspace, with equal weights. -/
def groundAverage (t K μ : ℝ) (L : ℕ) : State :=
  let c := -(boxPressure t K μ L) * volume L
  let a := fun i => if level t K μ L i = c then (1 : ℝ) else 0
  ∑ i, (a i / ∑ j, a j) • averaged L (eigenwave t K μ L i)

theorem groundAverage_limit (t K μ : ℝ) (L : ℕ) :
    Tendsto (fun β => gibbs t K μ β L) atTop (𝓝 (groundAverage t K μ L)) := by
  obtain ⟨ψ,hψ⟩ := exists_ground t K μ L
  obtain ⟨hmin,he⟩ := ground_min_mode hψ
  have hc : -boxPressure t K μ L * volume L = energy t K μ L ψ := by
    rw [hψ.pressure, neg_div, neg_neg, div_mul_cancel₀ _ (volume_pos _).ne']
  simp only [gibbs_mix, groundAverage, hc]
  apply tendsto_finsetSum
  intro i _
  exact (weight_limit (E := level t K μ L) hmin he i).smul tendsto_const_nhds

end Thermal

section Cooling

variable {t K μ : ℝ} {ω η : State}

/-- Every accumulation point with both scales diverging is a symmetric minimizer.
No assumption on the relative rates is needed. -/
theorem gibbs_limit {ι : Type} {l : Filter ι} [l.NeBot] {β : ι → ℝ} {L : ι → ℕ}
    (hβ : Tendsto β l atTop) (hL : Tendsto L l atTop)
    (hw : Tendsto (fun i => gibbs t K μ (β i) (L i)) l (𝓝 ω)) :
    Minimizes t K μ ω ∧ Symmetric ω := by
  have hloc : Local ω := by
    apply limit_local hw
    intro X _ f
    exact (hL.eventually (project_eventually_injective f)).mono fun i hi => gibbs_restrict f hi
  have ht : TI ω := ⟨hloc,limit_invariant hw (Eventually.of_forall fun i => gibbs_invariant _ _ _ _ _)⟩
  have he := (continuous_densityEnergy t K μ).continuousAt.tendsto.comp hw
  have hp := ((box_pressure_limit t K μ).comp hL).neg
  have hv : Tendsto (fun i => 1/β i) l (𝓝 0) := tendsto_const_nhds.div_atTop hβ
  have hle := le_of_tendsto_of_tendsto he (hp.add hv)
    ((hβ.eventually (eventually_gt_atTop 0)).mono fun i hi => (thermal_energy_bounds t K μ _ hi).2)
  rw [add_zero] at hle
  obtain ⟨ξ,hξ⟩ := ti_exists t K μ
  refine ⟨⟨ht,fun ζ hz => hle.trans (hξ.pressure.symm.le.trans (hξ.2 ζ hz))⟩,?_⟩
  intro w hw'
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp hw w)
    tendsto_const_nhds (Eventually.of_forall fun i => gibbs_symmetric _ _ _ _ _ w hw')

theorem symmetric_exists (t K μ : ℝ) : ∃ ω, Minimizes t K μ ω ∧ Symmetric ω := by
  obtain ⟨ω,_,u,hu,hω⟩ := bounded_compact.tendsto_subseq
    (x := fun n : ℕ => gibbs t K μ n n) (fun n => gibbs_bounded _ _ _ _ _)
  exact ⟨ω,gibbs_limit (tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop)
    hu.tendsto_atTop hω⟩

def Agree (t K μ : ℝ) : Prop :=
  ∀ ω η, Minimizes t K μ ω → Minimizes t K μ η → ∀ w, charge w = 0 → ω w = η w

theorem Agree.unique (ha : Agree t K μ) (h : Minimizes t K μ ω) (k : Minimizes t K μ η)
    (hs : Symmetric ω) (hs' : Symmetric η) : ω = η := by
  funext w
  by_cases hw : charge w = 0
  · exact ha ω η h k w hw
  · exact (hs w hw).trans (hs' w hw).symm

theorem Agree.joint (ha : Agree t K μ) (h : Minimizes t K μ ω) (hs : Symmetric ω) :
    Tendsto (fun p : ℝ × ℕ => gibbs t K μ p.1 p.2) atTop (𝓝 ω) := by
  rw [← prod_atTop_atTop_eq]
  apply tendsto_of_subseq_tendsto
  intro p hp
  obtain ⟨η,_,u,hu,hη⟩ := bounded_compact.tendsto_subseq
    (x := fun n => gibbs t K μ (p n).1 (p n).2) (fun n => gibbs_bounded _ _ _ _ _)
  obtain ⟨k,ks⟩ := gibbs_limit (hp.fst.comp hu.tendsto_atTop)
    (hp.snd.comp hu.tendsto_atTop) hη
  rw [ha.unique h k hs ks]
  exact ⟨u,hη⟩

theorem groundAverage_tendsto
    (h : Tendsto (fun p : ℝ × ℕ => gibbs t K μ p.1 p.2) atTop (𝓝 ω)) :
    Tendsto (groundAverage t K μ) atTop (𝓝 ω) := by
  apply tendsto_pi_nhds.mpr
  intro w
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨⟨b,N⟩,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp
    (tendsto_pi_nhds.mp h w) (ε/2) (half_pos hε))
  refine eventually_atTop.2 ⟨N,fun L hL => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have hv := tendsto_pi_nhds.mp (groundAverage_limit t K μ L) w
  exact le_of_tendsto (hv.dist (tendsto_const_nhds (x := ω w)))
    ((eventually_ge_atTop b).mono fun β hβ => (hN (β,L) ⟨hβ,hL⟩).le)

theorem Agree.cool (ha : Agree t K μ) :
    ∃ ω : State, Minimizes t K μ ω ∧ Symmetric ω ∧
      Tendsto (fun p : ℝ × ℕ => gibbs t K μ p.1 p.2) atTop (𝓝 ω) ∧
      ∃ g : ℕ → State, (∀ L, Tendsto (fun β => gibbs t K μ β L) atTop (𝓝 (g L))) ∧
        Tendsto g atTop (𝓝 ω) := by
  obtain ⟨ω,h,hs⟩ := symmetric_exists t K μ
  have hj := ha.joint h hs
  exact ⟨ω,h,hs,hj,groundAverage t K μ,groundAverage_limit t K μ,groundAverage_tendsto hj⟩

end Cooling

end XY.Square
