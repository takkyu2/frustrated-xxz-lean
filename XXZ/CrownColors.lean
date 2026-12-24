module

public import XXZ.CrownPaint

/-!
# Compatible words after the sublattice change of variables
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crown

open Walls Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {σ τ : Config (Site L)} {e : Edge L}


variable (ho : 2 ∣ L+3)

theorem quiet_dye (e : Edge L) (σ τ : Config (Site L)) :
    Quiet e (dye ho σ) (dye ho τ) ↔ Quiet e σ τ := by simp only [Quiet,dye_eq]

theorem dye_injective : Function.Injective (dye ho) :=
  (show Function.Involutive (dye ho) from dye_dye ho).injective

theorem paired_iff (l : Letter L) (σ τ : Config (Site L)) :
    Paired l (dye ho σ) (dye ho τ) ↔ Allowed l σ τ := by
  cases l with
  | none => exact (dye_injective ho).eq_iff
  | some m =>
    rcases m with ⟨e,_|_⟩
    · simp only [Paired,dye_pair,Bool.false_eq_true,ite_false,(dye_injective ho).eq_iff,
        Allowed,false_and,or_false]
      exact ⟨fun ⟨he,_,h⟩ => ⟨he,h⟩,fun ⟨he,h⟩ => ⟨he,h ▸ he,h⟩⟩
    simp only [Paired,dye_pair,ite_true,quiet_dye,Allowed,true_and]
    refine ⟨fun ⟨he,hf,hq⟩ => ⟨he,quiet_options he hf hq⟩,?_⟩
    rintro ⟨he,rfl|rfl⟩
    · exact ⟨he,he,fun _ _ => rfl⟩
    exact ⟨he,switch_ok he⟩

variable {n : ℕ} [NeZero n]

def Valid (u : Story L n) (v : Film L n) : Prop :=
  ∀ i, Paired (u i) (v i) (v (i+1))

def paint (ho : 2 ∣ L+3) : Equiv.Perm (Film L n) where
  toFun v i := dye ho (v i)
  invFun v i := dye ho (v i)
  left_inv v := funext fun i => dye_dye ho (v i)
  right_inv v := funext fun i => dye_dye ho (v i)

theorem valid_iff (u : Story L n) (v : Film L n) :
    Compatible u (paint ho v) ↔ Valid u v := by
  unfold Compatible Valid
  apply forall_congr'
  intro i
  rw [← paired_iff ho]
  simp only [paint,Equiv.coe_fn_mk,dye_dye]

theorem ink_eq (h β : ℝ) (u : Story L n) :
    ink h β u = ∑ v : Film L n, if Valid u v then gift h β (paint ho v) else 0 := by
  rw [ink,← Equiv.sum_comp (paint ho)]
  simp_rw [valid_iff]

end XY.Square.Crown
