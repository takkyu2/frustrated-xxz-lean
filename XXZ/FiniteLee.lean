module

public import XXZ.Stat

/-!
# Finite-volume ground-state envelopes for the complete Fock space
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric

open Disk Upper NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X}

open Matrix

variable {t K μ h E : ℝ} {L : ℕ} {ψ : Wave (Site L)}

theorem bottom (hg : FieldGround t K μ h E L ψ) :
    (∀ v, mass v = 1 → (ev v (stat t K μ L h)).re ≤ -E) ∧
      ∃ v, mass v = 1 ∧ (ev v (stat t K μ L h)).re = -E := by
  constructor
  · intro v hv
    have hh : E * mass (quarter v) ≤ (ev (quarter v) (fieldOp t K μ h L)).re :=
      (in_field.mpr hg).2.2 (quarter v)
    rw [quarter_norm,hv,mul_one] at hh
    rw [stat_ev]
    exact neg_le_neg hh
  obtain ⟨v,rfl⟩ := quarter_surjective _ ψ
  refine ⟨v,(quarter_norm v).symm.trans hg.unit,?_⟩
  have he := hg.ev_zero
  rw [gapOp,ev_sub,ev_smul,ev_one,hg.unit,Complex.ofReal_one,mul_one] at he
  rw [stat_ev,sub_eq_zero.mp he,Complex.ofReal_re]

def low (t K μ h : ℝ) (L : ℕ) := (exists_field t K μ h L).choose

theorem ground_low (t K μ h : ℝ) (L : ℕ) :
    ∃ ψ, FieldGround t K μ h (low t K μ h L) L ψ :=
  (exists_field t K μ h L).choose_spec

theorem eq_low (hg : FieldGround t K μ h E L ψ) : E = low t K μ h L := by
  obtain ⟨v,hv⟩ := ground_low t K μ h L
  obtain ⟨p,x,hx,ex⟩ := bottom hg
  obtain ⟨q,y,hy,ey⟩ := bottom hv
  linarith only [p y hy,q x hx,ex,ey]

theorem finite_envelope (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (μ : ℝ) (L : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Envelope (fun h => a * -low t K μ h L + b) := by
  refine stationary (D := stat t K μ L) ?_ (stat_good ht hk μ L) ?_ ?_ ?_ ha b
  · unfold stat; fun_prop
  · intro x _
    simp only [stat,IsHermitian,conjTranspose_add,conjTranspose_neg,conjTranspose_smul,
      Complex.star_def,Complex.conj_ofReal,(hamiltonian_hermitian _ _ _ _).eq,
      conjTranspose_sum, (W_h _).eq]
  · intro z _
    simp only [stat,conjTranspose_add,conjTranspose_neg,conjTranspose_smul,
      Complex.star_def, (hamiltonian_hermitian _ _ _ _).eq,conjTranspose_sum,(W_h _).eq]
    rw [show (z.re:ℂ) = (conj z + z)/2 by apply Complex.ext <;> simp]
    module
  intro x _
  obtain ⟨ψ,hψ⟩ := ground_low t K μ x L
  exact bottom hψ

theorem Envelope.scale {f : ℝ → ℝ} (hf : Envelope f) {s : ℝ} (hs : 0 < s) :
    Envelope (fun h => f (s*h)) := by
  obtain ⟨F,hd,hu,he⟩ := hf
  have hb : Set.MapsTo (fun z : ℂ => (s:ℂ)*z) right right := by
    intro z hz
    apply show ∀ v : ℂ, 0 < v.re → v ∈ right from fun _ h => h
    simpa using (mul_pos hs (show 0 < z.re from hz))
  refine ⟨fun z => F (s*z),hd.comp (by fun_prop) hb,?_,?_⟩
  · intro z hz
    simpa using hu _ (hb hz)
  intro x hx
  simpa using he _ (mul_pos hs hx)

end XY.Square.Ray
