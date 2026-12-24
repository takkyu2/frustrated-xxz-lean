module

public import XXZ.Axes

/-!
# Diamagnetism, the current spectral measure, and saturation of the optical kernel
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

open scoped ComplexOrder

variable {t K μ ν : ℝ} {L : ℕ} {ψ : Wave (Site L)}

def forward (L : ℕ) (a : Bool) : Op (Site L) := ∑ x, bond L x a

def contact (t : ℝ) (L : ℕ) (a : Bool) : Op (Site L) :=
  (t:ℂ) • (forward L a + (forward L a)ᴴ)

theorem forward_positive (L : ℕ) (a : Bool) : EntryPos (forward L a) := by
  have hp (x : Site L) (b : Bool) : EntryPos (ladder x b) := by
    intro i j
    simp only [ladder, Matrix.of_apply]
    split <;> simp
  intro i j
  rw [forward,Matrix.sum_apply]
  exact Finset.sum_nonneg fun x _ => (hp x true).mul (hp _ false) i j

theorem contact_deform (ht : 0 ≤ t) (L : ℕ) (a : Bool) :
    Deforms (-contact t L a) (current t L a) (contact t L a) := by
  have h := (forward_positive L a).deform 1
  have h' := (h.add h.adj).scale ht
  simp only [Complex.ofReal_one, mul_one,one_pow,one_smul,
    Matrix.conjTranspose_neg,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_I,
    neg_smul,← sub_eq_add_neg,← smul_sub,smul_smul] at h'
  rw [current,Finset.sum_sub_distrib,← Matrix.conjTranspose_sum]
  rw [mul_comm Complex.I,contact,← smul_neg,neg_add]
  exact h'

theorem static_contact (ht : 0 ≤ t) (L : ℕ) (a : Bool) :
    Deforms (-contact t L a) 0 0 := by
  have h := (forward_positive L a).deform 0
  have h' := (h.add h.adj).scale ht
  rw [contact,← smul_neg,neg_add]
  simpa using h'

theorem H_split (t K μ : ℝ) (L : ℕ) (a : Bool) :
    hamiltonian t K μ L = -contact t L a + -contact t L (!a) + hamiltonian 0 K μ L := by
  simp only [hamiltonian,contact,forward,Matrix.conjTranspose_sum,Complex.ofReal_zero,neg_zero,
    zero_smul,Finset.sum_const_zero,Fintype.sum_bool,Finset.sum_sub_distrib,← Finset.smul_sum,
    Finset.sum_add_distrib, Finset.sum_neg_distrib,neg_smul,smul_add]
  cases a <;> simp only [Bool.not_false,Bool.not_true] <;> abel

theorem deform_H (ht : 0 ≤ t) (K μ E : ℝ) (L : ℕ) (a : Bool) :
    Deforms (shifted t K μ E L) (current t L a) (contact t L a) := by
  have hd : Deforms (hamiltonian 0 K μ L) 0 0 :=
    deform_static fun v => energy_modulus le_rfl K μ L v
  have hh := (((contact_deform ht L a).add (static_contact ht L (!a))).add hd).add
    (deform_constant (X := Site L) (-E))
  rw [shifted,H_split t K μ L a]
  simpa only [Complex.ofReal_neg,neg_smul,← sub_eq_add_neg,add_zero] using hh

theorem shifted_hermitian (t K μ E : ℝ) (L : ℕ) : (shifted t K μ E L).IsHermitian := by
  apply (hamiltonian_hermitian t K μ L).sub
  simp [Matrix.IsHermitian,Matrix.conjTranspose_smul]

theorem Ground.lower (h : Ground t K μ L ψ) (v : Wave (Site L)) :
    0 ≤ (ev v (shifted t K μ (energy t K μ L ψ) L)).re := by
  rw [ev_shifted]
  exact sub_nonneg.mpr (h.rayleigh v)

theorem Ground.gap_nonneg (h : Ground t K μ L ψ) (i : Config (Site L)) :
    0 ≤ (shifted_hermitian t K μ (energy t K μ L ψ) L).eigenvalues i :=
  (h.lower (mode (shifted_hermitian _ _ _ _ _) i)).trans_eq (mode_energy _ i)

theorem Ground.current_bound (h : Ground t K μ L ψ) (ht : 0 < t) (a : Bool)
    (v : Wave (Site L)) :
    2*(br v (current t L a *ᵥ ψ)).re - (ev v (shifted t K μ (energy t K μ L ψ) L)).re ≤
      t * (ev ψ (forward L a)).re := by
  have hp : Perturbation (shifted t K μ (energy t K μ L ψ) L) (current t L a) (contact t L a) := by
    filter_upwards [deform_H ht.le K μ (energy t K μ L ψ) L a] with s hs w
    exact (h.lower (XY.modulus w)).trans (hs w)
  have hz : (ev ψ (shifted t K μ (energy t K μ L ψ) L)).re = 0 := by
    rw [ev_shifted,h.1,mul_one,sub_self]
  have he := hp.hessian hz (current_hermitian _ _ _) v
  rw [contact,ev_smul,real_mul_re,ev_add,ev_adjoint,Complex.add_re,Complex.conj_re] at he
  linarith

def Ground.lines (h : Ground t K μ L ψ) (k : Bool) : Lines where
  box := L
  gap := (shifted_hermitian t K μ (energy t K μ L ψ) L).eigenvalues
  weight i := ‖br (mode (shifted_hermitian t K μ (energy t K μ L ψ) L) i)
    (current t L k *ᵥ ψ)‖^2/volume L
  gap_nn := h.gap_nonneg
  weight_nn _ := div_nonneg (sq_nonneg _) (volume_pos _).le

theorem Ground.response (h : Ground t K μ L ψ) (hν : 0 < ν) (a : Bool) :
    (h.lines a).response ν =
      (ev (current t L a *ᵥ ψ) (filterOp (shifted t K μ (energy t K μ L ψ) L) ν)).re / volume L := by
  rw [resolve_filter (shifted_hermitian _ _ _ _ _) hν,resolve_ev,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

theorem Ground.response_upper (h : Ground t K μ L ψ) (ht : 0 < t) (hν : 0 < ν) (a : Bool) :
    (h.lines a).response ν ≤ t * G (inBox L ψ) := by
  let v := current t L a *ᵥ ψ
  let H := shifted t K μ (energy t K μ L ψ) L
  have he := shifted_hermitian t K μ (energy t K μ L ψ) L
  have hw := h.current_bound ht a (filterOp H ν *ᵥ v)
  unfold v H at hw
  rw [br_adj,(filter_hermitian he hν).eq,br_ev,forward,
    (show UniformWave ψ from h.invariant ht).total_bond,h.axis_eq ht] at hw
  rw [h.response hν,div_le_iff₀ (volume_pos _)]
  linarith only [hw,filter_energy he h.gap_nonneg hν (current t L a *ᵥ ψ)]

theorem Ground.kubo_eq (h : Ground t K μ L ψ) (ht : 0 < t) (hν : 0 < ν) (a : Bool) :
    kubo t K μ a ν L ψ = 2*t*G (inBox L ψ) - 2*(h.lines a).response ν := by
  rw [kubo,h.response hν,shifted]
  rw [(show UniformWave ψ from h.invariant ht).total_bond,h.axis_eq ht]
  unfold filterOp
  have hv := volume_pos L
  field_simp

theorem Ground.kubo_bound (h : Ground t K μ L ψ) (ht : 0 < t) (hν : 0 < ν) (a : Bool) :
    0 ≤ kubo t K μ a ν L ψ ∧ kubo t K μ a ν L ψ ≤ 2*t*G (inBox L ψ) := by
  have hp : 0 ≤ (h.lines a).response ν :=
    Finset.sum_nonneg fun i _ => mul_nonneg ((h.lines a).weight_nn i)
      (Lines.kernel_nn ν ((h.lines a).gap_nn i))
  rw [h.kubo_eq ht hν]
  constructor <;> linarith [h.response_upper ht hν a]

theorem optical_zero (ht : 0 < t) (hz : ∀ ω, Minimizes t K μ ω → G ω = 0) (a : Bool) :
    Optical t K μ a 0 := by
  refine ⟨fun _ => 0,?_,tendsto_const_nhds⟩
  intro ν hn ε he
  have hc : Continuous (fun ω => 2*t*G ω) :=
    continuous_const.mul (Complex.continuous_re.comp (continuous_corr _ _))
  have hb := box_eventually (t := t) (K := K) (μ := μ)
    (s := {ω | 2*t*G ω < ε}) ht (isOpen_lt hc continuous_const) (fun ω h => by
      change 2*t*G ω < ε
      rwa [hz ω h,mul_zero])
  filter_upwards [hb] with L hL ψ h
  rw [sub_zero,abs_of_nonneg (h.kubo_bound ht hn a).1]
  exact (h.kubo_bound ht hn a).2.trans_lt (hL ψ h)

theorem saturated_optical (ht : 0 < t) (hK : -2*t < K) (hμ : μ ∉ band t K) (a : Bool) :
    Optical t K μ a 0 := by
  refine optical_zero ht (fun ω h => ?_) a
  rw [G,(saturated ht hK hμ).2 _ h _ _ (step_ne false),Complex.zero_re]

end XY.Square
