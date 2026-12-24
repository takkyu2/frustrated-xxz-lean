module

public import XXZ.TracePath

/-!
# Ground-state stability by two separate one-variable limits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper

open Disk NormedSpace Finset
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] {A : Op X} {ψ : Wave X} {n k : ℕ}

def kernel (A : Op X) (β : ℝ) := exp ((-(β:ℂ)) • A)

structure Law (ψ : Wave X) : Prop where
  unit : mass ψ = 1
  bound : ∀ {n : ℕ} {P : ℂ → Op X}, Line n P → ∀ y : ℂ, ∀ {z : ℂ}, 0 < z.im →
    ‖ev ψ (P y)‖ ≤ spread n z y * ‖ev ψ (P z)‖

theorem unique_mode (ha : A.IsHermitian) (hu : mass ψ = 1) (hz : A *ᵥ ψ = 0)
    {i} (hi : ∀ j, j ≠ i → 0 < ha.eigenvalues j) :
    ∃ c : ℂ, ‖c‖^2 = 1 ∧ ψ = c • mode ha i := by
  have hv (j) (hj : j ≠ i) : br (mode ha j) ψ = 0 := by
    have he := br_adj A (mode ha j) ψ
    rw [ha.eq] at he
    rw [hz,br_zero,mode_vector,smul_br,Complex.conj_ofReal] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (hi j hj).ne')
  let c := br (mode ha i) ψ
  have hh : ψ = c • mode ha i := by
    funext σ
    have he := br_modes ha (Pi.single σ 1) ψ
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by rw [hv j hj,mul_zero]),
      ← br_flip,mul_comm,← br_smul] at he
    simpa [c,br,Pi.single_apply,ite_mul] using he
  refine ⟨c,?_,hh⟩
  rw [hh,mass_smul,mode_unit,mul_one] at hu
  exact hu

theorem trace_limit (ha : A.IsHermitian) (hu : mass ψ = 1) (hz : A *ᵥ ψ = 0)
    {i} (h₀ : ha.eigenvalues i = 0) (hi : ∀ j, j ≠ i → 0 < ha.eigenvalues j) (B : Op X) :
    Tendsto (fun β : ℝ => (kernel A β * B).trace) atTop (𝓝 (ev ψ B)) := by
  obtain ⟨c,hc,rfl⟩ := unique_mode ha hu hz hi
  rw [ev_scale,hc,one_smul]
  simp only [kernel,← Complex.ofReal_neg,resolve_exp ha,trace_resolve]
  let f := fun j => if j = i then ev (mode ha i) B else 0
  have he : (∑ j, f j) = ev (mode ha i) B := by simp [f]
  conv => rhs; rw [← he]
  apply tendsto_finsetSum
  intro j _
  by_cases hj : j = i
  · simp [hj,h₀,f]
  have hs := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (hi j hj))
  simpa only [Function.comp_def,id_eq,f,hj,ite_false,neg_mul,Complex.ofReal_zero,zero_mul] using
    hs.ofReal.mul_const (ev (mode ha j) B)

theorem Law.two (h : Law ψ) {M : ℂ → ℂ → Op X} (hx : ∀ y : ℂ, 0 ≤ y.im → Line k (fun x => M x y))
    (hy : ∀ x : ℂ, 0 ≤ x.im → Line n (M x)) (h0 : ev ψ (M 0 0) ≠ 0) :
    OpenPair (fun x y => ev ψ (M x y)) := by
  intro x y hi hj
  have hu := h.bound (hx 0 le_rfl) 0 hi
  have hv := h.bound (hy x hi.le) 0 hj
  intro he
  change ev ψ (M x y) = 0 at he
  rw [he,norm_zero,mul_zero] at hv
  rw [norm_le_zero_iff.mp hv,norm_zero,mul_zero] at hu
  exact h0 (norm_le_zero_iff.mp hu)

theorem Law.nz (h : Law ψ) {M : ℂ → Op X} (hm : Line n M) (h0 : ev ψ (M 0) ≠ 0)
    (x : ℂ) (hx : 0 < x.im) : ev ψ (M x) ≠ 0 := by
  intro he
  have hu := h.bound hm 0 hx
  rw [he,norm_zero,mul_zero] at hu
  exact h0 (norm_le_zero_iff.mp hu)

variable {t K μ h E β : ℝ} {L : ℕ} {φ : Wave (Site L)}

theorem good_kernel (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (μ h E : ℝ) (L : ℕ) (hb : 0 ≤ β) :
    Good (kernel (gapOp t K μ h E L) β) := by
  refine ⟨?_,isUnit_exp _⟩
  rw [kernel,basis_exp]
  have he : (-(β:ℂ)) • gapOp t K μ h E L =
      (-(β:ℂ)) • fieldOp t K μ h L + ((β:ℂ)*E) • (1:Op (Site L)) := by
    unfold gapOp
    module
  rw [he,basis_add,basis_smul _ 1,basis_one]
  exact ((field_gen ht hk μ h hb _).add (scalar_gen _)).exp

theorem source_law (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L φ) : Law φ := by
  obtain ⟨i,h₀,hi⟩ := hg.gap_mode ht hk hh.le
  have hr := trace_limit (gap_hermitian t K μ h E L) hg.unit hg.zero h₀
    (fun j hj => lt_of_lt_of_le (by positivity) (hi j hj))
  refine ⟨hg.unit,?_⟩
  intro n P hP y z hz
  refine le_of_tendsto_of_tendsto (hr (P y)).norm ((hr (P z)).norm.const_mul _) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with β hb
  exact (hP.left (good_kernel ht hk μ h E L hb)).bound y hz

end XY.Square.Upper
