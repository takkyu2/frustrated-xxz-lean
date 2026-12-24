module

public import XXZ.Variational

/-!
# Translation invariance without a particle-number or parity restriction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

open scoped ComplexOrder

variable {X : Type} [Fintype X] {t K μ : ℝ} {L : ℕ} {ψ φ : Wave (Site L)}

theorem occupation_action (x y : X) (ψ : Wave X) (σ : Config X) :
    ((hop x x * hop y y) *ᵥ ψ) σ = if σ x ∧ σ y then ψ σ else 0 := by
  rw [← Matrix.mulVec_mulVec, number_action, number_action]
  split_ifs <;> simp_all

theorem joint_number (ψ : Wave X) (x y : X) :
    joint (pureMoments ψ) x y = ∑ σ, if σ x ∧ σ y then ‖ψ σ‖ ^ 2 else 0 := by
  rw [joint_pure, ev, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [occupation_action]
  split <;> simp [Complex.conj_mul', ← Complex.ofReal_pow]

theorem joint_modulus (ψ : Wave X) (x y : X) :
    joint (pureMoments (modulus ψ)) x y = joint (pureMoments ψ) x y := by
  simp [joint_number, modulus]

theorem energy_modulus (ht : 0 ≤ t) (K μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) :
    energy t K μ L (modulus ψ) ≤ energy t K μ L ψ := by
  simp only [energy_add, countPairs, joint_modulus]
  exact add_le_add_left (XY.energy_modulus ht μ L ψ) _

theorem occupation_commute (x y : X) : hop x x * hop y y = hop y y * hop x x := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  simp only [occupation_action, and_comm]

theorem interaction_hermitian (L : ℕ) : (interaction L).IsHermitian := by
  unfold Matrix.IsHermitian interaction
  simp only [Matrix.conjTranspose_sum, densityBond, Matrix.conjTranspose_mul, hop_adj]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => occupation_commute _ _

theorem hamiltonian_hermitian (t K μ : ℝ) (L : ℕ) : (hamiltonian t K μ L).IsHermitian := by
  rw [hamiltonian_add]
  apply (XY.hamiltonian_hermitian t μ L).add
  simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, (interaction_hermitian L).eq]

theorem pure_homogeneous (t K μ : ℝ) (L : ℕ) (φ : Wave (Site L)) :
    ∃ η, mass η = 1 ∧ energy t K μ L φ = mass φ * energy t K μ L η := by
  obtain ⟨η,he,hη⟩ := pure_normalize φ
  refine ⟨η,he,?_⟩
  rw [← total_pure, ← total_pure, hη]
  simp only [total, XY.total, pair, countPairs, joint, Pi.smul_apply, Complex.smul_re,
    smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

theorem Ground.rayleigh (h : Ground t K μ L ψ) (φ : Wave (Site L)) :
    energy t K μ L ψ * mass φ ≤ energy t K μ L φ := by
  obtain ⟨η,hη,he⟩ := pure_homogeneous t K μ L φ
  rw [he, mul_comm]
  exact mul_le_mul_of_nonneg_left (h.2 η hη) (mass_nonneg _)

def shifted (t K μ E : ℝ) (L : ℕ) : Op (Site L) :=
  hamiltonian t K μ L - (E : ℂ) • (1 : Op (Site L))

theorem ev_shifted (t K μ E : ℝ) (L : ℕ) (φ : Wave (Site L)) :
    (ev φ (shifted t K μ E L)).re = energy t K μ L φ - E * mass φ := by
  rw [shifted, ev_sub, ev_smul, ev_one]
  simp [energy]

theorem Ground.positive (h : Ground t K μ L ψ) :
    (shifted t K μ (energy t K μ L ψ) L).PosSemidef := by
  apply ev_real_le_posSemidef
  · apply (hamiltonian_hermitian t K μ L).sub
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
  · intro φ
    rw [ev_shifted]
    exact sub_nonneg.mpr (h.rayleigh φ)

def AtEnergy (t K μ E : ℝ) (L : ℕ) (φ : Wave (Site L)) : Prop :=
  hamiltonian t K μ L *ᵥ φ = (E : ℂ) • φ

theorem Ground.iff_eigen (h : Ground t K μ L ψ) (φ : Wave (Site L)) :
    energy t K μ L φ = energy t K μ L ψ * mass φ ↔ AtEnergy t K μ (energy t K μ L ψ) L φ := by
  rw [← sub_eq_zero, ← ev_shifted, quadratic_kernel h.positive]
  simp only [shifted, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero, AtEnergy]

theorem Ground.eigen (h : Ground t K μ L ψ) : AtEnergy t K μ (energy t K μ L ψ) L ψ :=
  (h.iff_eigen ψ).mp (by rw [h.1, mul_one])

theorem AtEnergy.combo {E : ℝ} {φ : Wave (Site L)} (h : AtEnergy t K μ E L ψ)
    (k : AtEnergy t K μ E L φ) (c d : ℂ) : AtEnergy t K μ E L (c • ψ - d • φ) := by
  unfold AtEnergy at *
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h, k,
    smul_sub, smul_comm c, smul_comm d]


theorem move_joint (e : Equiv.Perm X) (ψ : Wave X) (x y : X) :
    joint (pureMoments (move e ψ)) (e x) (e y) = joint (pureMoments ψ) x y :=
  congrArg Complex.re (move_moment e ψ [(x,true),(x,false),(y,true),(y,false)])

theorem translate_count (L : ℕ) (u : Site L) (ψ : Wave (Site L)) :
    countPairs L (pureMoments (translate L u ψ)) = countPairs L (pureMoments ψ) := by
  unfold countPairs translate
  rw [← Equiv.sum_comp (Equiv.addLeft u)
    (fun x => ∑ a, joint (pureMoments (move (Equiv.addLeft u) ψ)) x (x + project L (step a)))]
  have h (x y : Site L) : joint (pureMoments (move (Equiv.addLeft u) ψ)) (u+x) (u+y) =
      joint (pureMoments ψ) x y := move_joint (Equiv.addLeft u) _ _ _
  simp only [Equiv.coe_addLeft, add_assoc, h]

theorem translate_energy (t K μ : ℝ) (L : ℕ) (u : Site L) (ψ : Wave (Site L)) :
    energy t K μ L (translate L u ψ) = energy t K μ L ψ := by
  rw [energy_add, energy_add, XY.translate_energy, translate_count]

theorem Ground.translate (h : Ground t K μ L ψ) (u : Site L) :
    Ground t K μ L (XY.translate L u ψ) := by
  refine ⟨(move_mass _ _).trans h.1, ?_⟩
  intro φ hφ
  rw [translate_energy]
  exact h.2 φ hφ

theorem diagonal_zero {σ : Config (Site L)} (hz : φ σ = 0) :
    (interaction L *ᵥ φ) σ = 0 := by
  simp only [interaction, densityBond, Matrix.sum_mulVec, Finset.sum_apply,
    occupation_action, hz, ite_self, Finset.sum_const_zero]

theorem Ground.modulus_eigen (hg : Ground t K μ L ψ) (ht : 0 < t)
    (h : AtEnergy t K μ (energy t K μ L ψ) L φ) :
    AtEnergy t K μ (energy t K μ L ψ) L (modulus φ) := by
  rw [← hg.iff_eigen, mass_modulus]
  exact le_antisymm ((energy_modulus ht.le K μ L φ).trans_eq ((hg.iff_eigen φ).mpr h))
    (by simpa [mass_modulus] using hg.rayleigh (modulus φ))

theorem Ground.modulus (hg : Ground t K μ L ψ) (ht : 0 < t) :
    Ground t K μ L (XY.modulus ψ) :=
  ⟨(mass_modulus ψ).trans hg.1, fun _ hη => (energy_modulus ht.le _ _ _ _).trans (hg.2 _ hη)⟩

theorem Ground.zero_hop (hg : Ground t K μ L ψ) (ht : 0 < t)
    (h : AtEnergy t K μ (energy t K μ L ψ) L φ) (x : Site L) (a : Bool) :
    Equiv.swap x (x + project L (step a)) ∈ preserveZero φ := by
  intro σ hz
  by_cases he : σ x = σ (x + project L (step a))
  · rwa [swap_if_eq σ he]
  have hh := congrFun (hg.modulus_eigen ht h) σ
  have hz' : XY.modulus φ σ = 0 := by simp [XY.modulus, hz]
  rw [hamiltonian_add, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    diagonal_zero hz', smul_zero, add_zero, hamiltonian_action, Pi.smul_apply, hz', smul_zero] at hh
  simp only [ite_self, mul_zero, sub_zero, ← Finset.mul_sum] at hh
  have hne : -(t : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast ht.ne')
  have ht₀ := (mul_eq_zero.mp hh).resolve_left hne
  have hs := congrArg Complex.re ht₀
  simp only [Complex.re_sum, Complex.zero_re] at hs
  have hn (u : Site L) (b : Bool) :
      0 ≤ (swapWeight L σ (XY.modulus φ) u b).re := by
    unfold swapWeight
    dsimp only
    split <;> simp [XY.modulus]
  have hx := (Finset.sum_eq_zero_iff_of_nonneg
    (fun u _ => Finset.sum_nonneg fun b _ => hn u b)).mp hs x (Finset.mem_univ x)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hn x b)).mp hx a (Finset.mem_univ a)
  simpa [swapWeight, he, XY.modulus] using ha

theorem Ground.reference_eigen (hg : Ground t K μ L ψ) (ht : 0 < t) :
    AtEnergy t K μ (energy t K μ L ψ) L (reference L ψ) := by
  unfold AtEnergy reference
  rw [Matrix.mulVec_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply (hg.iff_eigen _).mp
  rw [translate_energy, show mass (XY.translate L u (XY.modulus ψ)) = mass (XY.modulus ψ)
    from move_mass (Equiv.addLeft u) _]
  exact (hg.iff_eigen _).mpr (hg.modulus_eigen ht hg.eigen)

theorem Ground.invariant (hg : Ground t K μ L ψ) (ht : 0 < t) (u : Site L) :
    XY.translate L u ψ = ψ := by
  have propagate {η} (hη : AtEnergy t K μ (energy t K μ L ψ) L η) (σ : Config (Site L))
      (hz : η σ = 0) : η (σ ∘ Equiv.addLeft u) = 0 :=
    (show Equiv.addLeft u ∈ preserveZero η from
      swaps_generate _ (hg.zero_hop ht hη) _) σ hz
  funext σ
  change ψ (σ ∘ Equiv.addLeft u) = ψ σ
  by_cases h : ψ σ = 0
  · exact (propagate hg.eigen σ h).trans h.symm
  have he := hg.eigen.combo (hg.reference_eigen ht) (reference L ψ σ) (ψ σ)
  have hz := propagate he σ (by simp [mul_comm])
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero, reference_invariant] at hz
  exact mul_left_cancel₀ (reference_nonzero σ h) (hz.trans (mul_comm _ _))

theorem Ground.averaged_eq (h : Ground t K μ L ψ) (ht : 0 < t) : averaged L ψ = inBox L ψ :=
  average_eq_of_invariant L ψ (h.invariant ht)

theorem bulk_minimizes {ω : State} (ht : 0 < t) (h : Bulk t K μ ω) : Minimizes t K μ ω := by
  obtain ⟨l,φ,hl,hφ,hw⟩ := h
  apply averaged_minimizes (ψ := φ) hl hφ
  simp_rw [fun n => (hφ n).averaged_eq ht]
  exact hw

end XY.Square
