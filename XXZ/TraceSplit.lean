module

public import XXZ.ThermalLog

/-!
# Exact trace factorization for a site embedding and its commutant
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Heat

open Matrix Finset
open scoped Matrix.Norms.Operator

variable {t K μ β r h : ℝ} {L M N : ℕ}
  {X Y I : Type} [Fintype X] [Fintype Y] {A B H : Op X}

def embed (f : X ↪ Y) : Op X →ₐ[ℂ] Op Y :=
  AlgHom.mk' { toFun := extendOp f
               map_add' := extend_add f
               map_mul' := extend_mul f
               map_zero' := extend_zero f
               map_one' := extend_one f } (extend_smul f)

theorem embed_exp (f : X ↪ Y) (A : Op X) :
    NormedSpace.exp (extendOp f A) = extendOp f (NormedSpace.exp A) :=
  (NormedSpace.map_exp (embed f) (embed f).toLinearMap.continuous_of_finiteDimensional A).symm

theorem sandwich (A : Op X) (i j : Config X) :
    Matrix.single i j 1 * A * Matrix.single j i 1 = A j j • Matrix.single i i 1 := by
  ext a b
  by_cases h : b = i
  · subst b
    rw [mul_single_apply_same]
    by_cases ha : a = i
    · subst a
      rw [single_mul_apply_same]
      simp
    rw [single_mul_apply_of_ne _ _ _ _ _ ha]
    simp [Matrix.single,Ne.symm ha]
  rw [mul_single_apply_of_ne _ _ _ _ _ h]
  simp [Matrix.single,Ne.symm h]

theorem trace_form (f : Op X →ₗ[ℂ] ℂ) (hc : ∀ A B, f (A*B) = f (B*A)) (A : Op X) :
    (Fintype.card (Config X) : ℂ) * f A = A.trace * f 1 := by
  have he (i j : Config X) : f (Matrix.single j j 1 * A) = A j j * f (Matrix.single i i 1) := by
    have hk := congrArg f (sandwich A i j)
    rw [hc,← mul_assoc,single_mul_single_same,one_mul,map_smul,smul_eq_mul] at hk
    exact hk
  have ht (i : Config X) : f A = A.trace * f (Matrix.single i i 1) := by
    have hh := sum_congr (s₁ := univ) rfl (fun j _ => he i j)
    rw [← map_sum,← sum_mul,Matrix.sum_single_one,one_mul,← sum_mul] at hh
    exact hh
  have hh := sum_congr (s₁ := univ) rfl (fun i _ => ht i)
  rwa [sum_const,card_univ,nsmul_eq_mul,← mul_sum,← map_sum,Matrix.sum_single_one] at hh

theorem trace_split (f : X ↪ Y) {B : Op Y} (hc : ∀ C, Commute (extendOp f C) B) (A : Op X) :
    (Fintype.card (Config X) : ℂ) * (extendOp f A * B).trace = A.trace * B.trace := by
  let φ : Op X →ₗ[ℂ] ℂ :=
    { toFun := fun C => (extendOp f C * B).trace
      map_add' := fun C D => by rw [extend_add,add_mul,Matrix.trace_add]
      map_smul' := fun c C => by rw [extend_smul,Matrix.smul_mul,Matrix.trace_smul]; rfl }
  have he (C D) : φ (C*D) = φ (D*C) := by
    change (extendOp f (C*D) * B).trace = (extendOp f (D*C) * B).trace
    rw [extend_mul,extend_mul,mul_assoc,trace_mul_comm, mul_assoc,← (hc C).eq,← mul_assoc]
  rw [show B.trace = φ 1 by change _ = (extendOp f 1 * B).trace; rw [extend_one,one_mul]]
  exact trace_form φ he A

end Heat

end XY.Square
