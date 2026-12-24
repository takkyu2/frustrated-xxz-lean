module

public import XXZ.Diamagnetism

/-!
# A uniform real transverse source and its complete Fock ground space
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

variable {t K μ h E ν : ℝ} {L : ℕ} {ψ : Wave (Site L)}

def fieldOp (t K μ h : ℝ) (L : ℕ) :=
  hamiltonian t K μ L - (h:ℂ) • XY.transverse (Site L)

def gapOp (t K μ h E : ℝ) (L : ℕ) :=
  fieldOp t K μ h L - (E:ℂ) • (1 : Op (Site L))

structure FieldGround (t K μ h E : ℝ) (L : ℕ) (ψ : Wave (Site L)) : Prop where
  unit : mass ψ = 1
  zero : gapOp t K μ h E L *ᵥ ψ = 0
  lower : ∀ v, 0 ≤ (ev v (gapOp t K μ h E L)).re

theorem field_hermitian (t K μ h : ℝ) (L : ℕ) : (fieldOp t K μ h L).IsHermitian := by
  apply (hamiltonian_hermitian _ _ _ _).sub
  simp only [Matrix.IsHermitian,XY.transverse,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,Matrix.conjTranspose_sum,Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose,add_comm]

theorem gap_hermitian (t K μ h E : ℝ) (L : ℕ) : (gapOp t K μ h E L).IsHermitian := by
  apply (field_hermitian _ _ _ _ _).sub
  simp [Matrix.IsHermitian,Matrix.conjTranspose_smul]

@[simp] theorem gap_zero_field (t K μ E : ℝ) (L : ℕ) :
    gapOp t K μ 0 E L = shifted t K μ E L := by simp [gapOp,fieldOp,shifted]

theorem Ground.toField (hg : Ground t K μ L ψ) : FieldGround t K μ 0 (energy t K μ L ψ) L ψ := by
  constructor
  · exact hg.1
  · rw [gap_zero_field,← quadratic_kernel hg.positive,ev_shifted,hg.1,mul_one,sub_self]
  · intro v
    rw [gap_zero_field,ev_shifted]
    exact sub_nonneg.mpr (hg.rayleigh v)

theorem FieldGround.ev_zero (hg : FieldGround t K μ h E L ψ) :
    ev ψ (gapOp t K μ h E L) = 0 := by
  rw [← br_ev, hg.zero,br_zero]


theorem move_gap {p : Equiv.Perm (Site L)} {q : Equiv.Perm Bool}
    (g : PreservesSteps p q) (t K μ h E : ℝ) :
    MovesOp p (gapOp t K μ h E L) (gapOp t K μ h E L) := by
  refine MovesOp.sub ((move_H g t K μ).sub (MovesOp.smul _ (MovesOp.sum p ?_)))
    (MovesOp.smul _ (.one _))
  intro x
  simp only [ladder_adj]
  exact MovesOp.add (by simpa using MovesOp.word p [(x,false)])
    (by simpa using MovesOp.word p [(x,true)])

theorem FieldGround.translate_zero (hg : FieldGround t K μ h E L ψ) (x : Site L) :
    gapOp t K μ h E L *ᵥ translate L x ψ = 0 := by
  rw [translate,move_gap (translation_steps L x) t K μ h E ψ,hg.zero]
  rfl

theorem exists_field (t K μ h : ℝ) (L : ℕ) : ∃ E ψ, FieldGround t K μ h E L ψ := by
  let A := field_hermitian t K μ h L
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ A.eigenvalues Finset.univ_nonempty
  refine ⟨A.eigenvalues i,mode A i,mode_unit A i,?_,?_⟩
  · rw [gapOp,Matrix.sub_mulVec,mode_vector A,Matrix.smul_mulVec,Matrix.one_mulVec,sub_self]
  intro v
  rw [gapOp,resolve_shift A,resolve_ev]
  exact Finset.sum_nonneg fun j hj => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hi j hj))

theorem gap_energy (t K μ h E : ℝ) (v : Wave (Site L)) :
    (ev v (gapOp t K μ h E L)).re =
      energy t K μ L v - h*(ev v (XY.transverse (Site L))).re - E*mass v := by
  rw [gapOp,fieldOp,ev_sub,ev_sub,ev_smul,ev_smul,ev_one]
  simp [energy]

theorem FieldGround.modulus (hg : FieldGround t K μ h E L ψ) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    FieldGround t K μ h E L (XY.modulus ψ) := by
  refine ⟨(mass_modulus _).trans hg.unit,?_,hg.lower⟩
  apply (quadratic_kernel (ev_real_le_posSemidef (gap_hermitian _ _ _ _ _ _) hg.lower)).mp
  refine le_antisymm (le_trans ?_ (le_of_eq (congrArg Complex.re hg.ev_zero))) (hg.lower _)
  rw [gap_energy,gap_energy,mass_modulus]
  exact sub_le_sub (sub_le_sub (energy_modulus ht _ _ _ _)
    (mul_le_mul_of_nonneg_left (transverse_modulus _) hh)) le_rfl

theorem uniform_field (ht : 0 < t) (K μ : ℝ) (hh : 0 ≤ h) (L : ℕ) :
    ∃ E ψ, FieldGround t K μ h E L ψ ∧ UniformWave ψ := by
  obtain ⟨E,v,hv⟩ := exists_field t K μ h L
  have hm := hv.modulus ht.le hh
  have hn : ∃ σ, v σ ≠ 0 := by
    by_contra! ha
    have hu := hv.unit
    simp [mass,ha] at hu
  obtain ⟨σ,hσ⟩ := hn
  obtain ⟨z,hz⟩ := normalize_wave _ (mass_pos_at (reference_nonzero σ hσ))
  refine ⟨E,z • reference L v,⟨hz,?_,hv.lower⟩,?_⟩
  · rw [Matrix.mulVec_smul,reference,Matrix.mulVec_sum]
    simp only [hm.translate_zero,Finset.sum_const_zero,smul_zero]
  intro x
  funext τ
  exact congrArg (fun u : ℂ => z • u) (reference_invariant (ψ:=v) x τ)


variable {ω : State}

theorem FieldGround.le_total (hg : FieldGround t K μ h E L ψ) {m}
    (hm : m ∈ ensembles (Site L)) : E ≤ total t K μ L m - h*(2*bias L m) := by
  refine ensemble_induction hm (fun n => E ≤ total t K μ L n - h*(2*bias L n))
    (isClosed_le continuous_const ?_) ?_ ?_
  · unfold total XY.total pair countPairs joint bias; fun_prop
  · intro x hx y hy a b ha hb hab
    rw [total_convex,bias_mix]
    linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
      congrArg (· * E) hab]
  · intro ψ hψ
    rw [total_pure,bias_pure]
    have he := hg.lower ψ
    rw [gap_energy,hψ,mul_one] at he
    exact sub_nonneg.mp he

theorem UniformWave.energy (hi : UniformWave ψ) (t K μ : ℝ) :
    densityEnergy t K μ (inBox L ψ) = XY.Square.energy t K μ L ψ / volume L := by
  rw [← average_eq_of_invariant L ψ hi,averaged_energy]

theorem FieldGround.value (hg : FieldGround t K μ h E L ψ) (hi : UniformWave ψ) :
    densityEnergy t K μ (inBox L ψ) - 2*h*(amplitude (inBox L ψ)).re = E / volume L := by
  have hv := congrArg Complex.re hg.ev_zero
  rw [gap_energy,hg.unit,mul_one,Complex.zero_re,transverse_ev] at hv
  simp only [hi.destroy,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hv
  rw [UniformWave.energy hi]
  have hh := volume_pos L
  field_simp
  unfold volume
  linarith only [hv]

theorem FieldGround.compare (hg : FieldGround t K μ h E L ψ) (hi : UniformWave ψ) (hw : TI ω) :
    densityEnergy t K μ (inBox L ψ) - 2*h*(amplitude (inBox L ψ)).re ≤
      densityEnergy t K μ ω - 2*h*(amplitude ω).re + (8*|t|+4*|K|)/(L+3:ℝ) := by
  have hx := hg.le_total (hw.1 (Site L) (liftSite L))
  rw [hw.bias_eq] at hx
  rw [hg.value hi,div_le_iff₀ (volume_pos L)]
  refine (hx.trans (sub_le_sub (seam_total _ _ _ _ hw) le_rfl)).trans_eq ?_
  rw [volume_eq]
  have hl : 0 < (L:ℝ)+3 := by positivity
  field_simp
  ring

theorem UniformWave.lower (hi : UniformWave ψ) (hw : mass ψ = 1) (t K μ : ℝ) :
    -boxPressure t K μ L ≤ densityEnergy t K μ (inBox L ψ) := by
  obtain ⟨v,hv⟩ := exists_ground t K μ L
  rw [UniformWave.energy hi,← hv.averaged_energy,averaged_energy]
  exact div_le_div_of_nonneg_right (hv.2 _ hw) (volume_pos L).le

namespace FieldGround

variable (hg : FieldGround t K μ h E L ψ)

include hg in
theorem nonneg (i : Config (Site L)) : 0 ≤ (gap_hermitian t K μ h E L).eigenvalues i :=
  (hg.lower (mode (gap_hermitian t K μ h E L) i)).trans_eq (mode_energy _ i)

def lines (k : Bool) : Lines where
  box := L
  gap := (gap_hermitian t K μ h E L).eigenvalues
  weight i := ‖br (mode (gap_hermitian t K μ h E L) i) (current t L k *ᵥ ψ)‖^2/volume L
  gap_nn := hg.nonneg
  weight_nn _ := div_nonneg (sq_nonneg _) (volume_pos _).le

theorem expectation (k : Bool) (f : ℝ → ℝ) :
    ∑ i, (hg.lines k).weight i*f ((hg.lines k).gap i) =
      (ev (current t L k *ᵥ ψ) (resolve (gap_hermitian t K μ h E L)
        (fun i => (f ((gap_hermitian t K μ h E L).eigenvalues i):ℂ)))).re / volume L := by
  rw [resolve_ev,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

theorem lines_moment (k : Bool) (n : ℕ) :
    (hg.lines k).moment n = (ev (current t L k *ᵥ ψ) (gapOp t K μ h E L ^ n)).re / volume L := by
  rw [resolve_pow (gap_hermitian t K μ h E L)]
  simpa only [Complex.ofReal_pow,Lines.moment] using hg.expectation k (fun x => x^n)

theorem lines_response (hν : 0 < ν) (k : Bool) :
    (hg.lines k).response ν =
      (ev (current t L k *ᵥ ψ) (filterOp (gapOp t K μ h E L) ν)).re / volume L := by
  rw [resolve_filter (gap_hermitian t K μ h E L) hν]
  exact hg.expectation k (Lines.kernel ν)


end FieldGround

theorem ad_field (t K μ h E : ℝ) (L : ℕ) :
    adOp (gapOp t K μ h E L) = adOp (fieldOp t K μ h L) := by
  funext A
  rw [gapOp,sub_ad,smul_ad,show adOp 1 A = 0 by simp [adOp],smul_zero,sub_zero]

theorem FieldGround.moment_odd (hg : FieldGround t K μ h E L ψ) (k : Bool)
    {n : ℕ} (hn : Odd n) :
    (hg.lines k).moment n =
      (ev ψ (adOp (current t L k) ((adOp (fieldOp t K μ h L))^[n] (current t L k)))).re /
        (2*volume L) := by
  rw [hg.lines_moment,← ad_field t K μ h E L,iter_odd
    (gap_hermitian t K μ h E L) (current_hermitian t L k) hg.zero hn]
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

end XY.Square
