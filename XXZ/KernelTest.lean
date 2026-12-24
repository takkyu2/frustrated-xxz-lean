module

public import XXZ.Evolution

/-!
# Injective sampling of spin symbols and a compact set of normalized matrices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

open Finset
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X]

def emptyBits (X : Type) : Config X := fun _ => false

def sample : Mat := Matrix.of fun i j => leg (if i then 1/2 else 0) j
def recover : Mat := Matrix.of fun i j => if i then (if j then 2 else -2) else
  (if j then 0 else 1)

theorem sample_left : recover * sample = 1 := by
  ext i j
  cases i <;> cases j <;> norm_num [recover,sample,leg,Matrix.mul_apply]

theorem Vanishes.zero {A : Op X} (h : Vanishes A) : A = 0 := by
  let T := tensor (fun _ : X => sample)
  let S := tensor (fun _ : X => recover)
  have he : S * T = 1 := by simp [S,T,tensor_mul,sample_left]
  let x (σ : Config X) (i : X) : ℂ := if σ i then 1/2 else 0
  have hx (σ : Config X) : Inside (x σ) := by
    intro i
    dsimp [x]; split <;> norm_num
  have hv : T * (A * Tᵀ) = 0 := by
    ext σ τ
    have hu := h _ _ (hx σ) (hx τ)
    simp only [symbol] at hu
    rw [Matrix.zero_apply,← hu]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,T,tensor,Matrix.of_apply,sample,
      mono,x,mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  have hz := congrArg (fun M => S * M * Sᵀ) hv
  change S * (T * (A * Tᵀ)) * Sᵀ = S * (0:Op X) * Sᵀ at hz
  rwa [← mul_assoc S T,he,one_mul,mul_assoc,← Matrix.transpose_mul,he,Matrix.transpose_one,
    mul_one,mul_zero,zero_mul] at hz

def corner (A : Op X) := A (emptyBits X) (emptyBits X)

theorem mono_zero (σ : Config X) : mono 0 σ = if σ = emptyBits X then 1 else 0 := by
  by_cases h : σ = emptyBits X
  · subst σ; simp [mono,leg,emptyBits]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change σ i ≠ false at hi
  exact prod_eq_zero (mem_univ i) (by simp [leg,hi])

theorem symbol_zero (A : Op X) : symbol A 0 0 = corner A := by
  simp [symbol,mono_zero,mul_ite,corner]

theorem NZ.corner_ne {A : Op X} (h : NZ A) : corner A ≠ 0 := by
  rw [← symbol_zero]
  exact h _ _ (by intro; simp) (by intro; simp)

theorem Stable.nz {A : Op X} (h : Stable A) (ha : A ≠ 0) : NZ A :=
  h.resolve_right (fun k => ha k.zero)

theorem Stable.smul {A : Op X} (h : Stable A) {c : ℂ} (hc : c ≠ 0) : Stable (c • A) := by
  have e (x y : X → ℂ) : symbol (c • A) x y = c * symbol A x y := by
    simp [symbol,mul_sum,mul_assoc]
  rcases h with h|h
  · left
    intro x y hx hy
    rw [e]; exact mul_ne_zero hc (h _ _ hx hy)
  right
  intro x y hx hy
  rw [e,h _ _ hx hy,mul_zero]

variable [DecidableEq X]

theorem stable_closed : IsClosed {A : Op X | Stable A} := by
  rw [isClosed_iff_clusterPt]
  intro A h
  have : (𝓝 A ⊓ 𝓟 {A | Stable A}).NeBot := h
  exact stable_limit (A := id) (l := 𝓝 A ⊓ 𝓟 {A | Stable A})
    (Eventually.filter_mono inf_le_right (eventually_principal.mpr fun _ h => h))
    (tendsto_id.mono_left inf_le_left)

theorem relative_bound (f : Op X → ℂ) (hf : Continuous f)
    (hs : ∀ (c : ℂ) A, f (c • A) = c^2 * f A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Op X, NZ A → ‖f A‖ ≤ C * ‖corner A‖^2 := by
  let s := Metric.sphere (0:Op X) 1 ∩ {A : Op X | Stable A}
  have hc : IsCompact s := (isCompact_sphere _ _).inter_right stable_closed
  have hn : s.Nonempty := ⟨1,by simp,stable_one⟩
  have hne (A) (ha : A ∈ s) : corner A ≠ 0 :=
    (ha.2.nz (fun e => by have hv := ha.1; simp [e] at hv)).corner_ne
  have hu : ContinuousOn (fun A => ‖f A‖ / ‖corner A‖^2) s := by
    apply hf.norm.continuousOn.div
    · unfold corner
      fun_prop
    exact fun a ha => pow_ne_zero _ (norm_ne_zero_iff.mpr (hne a ha))
  obtain ⟨B,hb,hm⟩ := hc.exists_isMaxOn hn hu
  refine ⟨‖f B‖ / ‖corner B‖^2,by positivity,?_⟩
  intro A ha
  have hp : A ≠ 0 := fun e => ha.corner_ne (by simp [e,corner])
  let c : ℂ := (‖A‖:ℂ)⁻¹
  have hc' : c ≠ 0 := by simp [c,hp]
  have hw : c • A ∈ s := by
    refine ⟨?_,Stable.smul (Or.inl ha) hc'⟩
    simp [c,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
  have hcv := hne _ hw
  have hv := (div_le_iff₀ (by positivity : 0 < ‖corner (c • A)‖^2)).mp (hm hw)
  rw [hs,norm_mul,norm_pow,show corner (c • A) = c*corner A from rfl,norm_mul,mul_pow] at hv
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ‖c‖^2)
  exact hv.trans_eq (by ring)

end XY.Square.Disk
