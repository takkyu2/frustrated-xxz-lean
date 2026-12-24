module

public import XXZ.Stationary
public import XXZ.Operation

/-!
# Continuous full-space support values and exact zeroth order cancellation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X} {a b : ℝ} {d e : ℕ}


def crest (A : Op X) := sSup ((fun ψ => val ψ A) '' {ψ : Wave X | mass ψ = 1})

theorem Cap.unit (h : ∀ ψ, mass ψ = 1 → val ψ A ≤ a) : Cap A a := by
  have hh : Instrument.Lower (a • (1:Op X) - A) := by
    refine Instrument.Lower.normalize ?_
    intro ψ hψ
    change 0 ≤ val ψ _
    rw [val_sub,val_scale,val_one,hψ,mul_one]
    exact sub_nonneg.mpr (h ψ hψ)
  intro ψ
  have ht : 0 ≤ val ψ _ := hh ψ
  rw [val_sub,val_scale,val_one] at ht
  exact sub_nonneg.mp ht

theorem crest_spec (A : Op X) : Cap A (crest A) ∧ Earn A (crest A) := by
  obtain ⟨ψ,hψ,hh⟩ := (unit_compact X).exists_isMaxOn (unit_nonempty X)
    (Complex.continuous_re.comp (continuous_ev A)).continuousOn
  have hm : IsGreatest ((fun φ => val φ A) '' {φ | mass φ = 1}) (val ψ A) := by
    refine ⟨⟨ψ,hψ,rfl⟩,?_⟩
    rintro _ ⟨φ,hφ,rfl⟩
    exact hh hφ
  rw [show crest A = val ψ A from hm.csSup_eq]
  exact ⟨Cap.unit (fun φ hφ => hh hφ),ψ,hψ,le_rfl⟩

theorem crest_le (h : Cap A a) : crest A ≤ a := by
  obtain ⟨ψ,hψ,hv⟩ := (crest_spec A).2
  exact hv.trans ((h ψ).trans_eq (by rw [hψ,mul_one]))

theorem le_crest (h : Earn A a) : a ≤ crest A := by
  obtain ⟨ψ,hψ,hv⟩ := h
  exact hv.trans (((crest_spec A).1 ψ).trans_eq (by rw [hψ,mul_one]))

theorem crest_add (A B : Op X) : crest (A+B) ≤ crest A + ‖B‖ := by
  apply crest_le
  intro ψ
  rw [val_add,add_mul]
  exact add_le_add ((crest_spec A).1 ψ) (val_norm _ _)

theorem crest_sub (A B : Op X) : crest A - crest B ≤ ‖A-B‖ := by
  have h := crest_add B (A-B)
  rw [add_sub_cancel] at h
  linarith

@[fun_prop] theorem crest_cont (X : Type) [Fintype X] : Continuous (crest (X := X)) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
  intro A B
  rw [Real.dist_eq,dist_eq_norm]
  simp only [NNReal.coe_one,one_mul]
  exact abs_sub_le_iff.mpr ⟨crest_sub _ _,by rw [norm_sub_rev]; exact crest_sub _ _⟩

end XY.Square.Pulse
