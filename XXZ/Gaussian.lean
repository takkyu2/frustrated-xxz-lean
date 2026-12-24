module

public import XXZ.ReflectTotal
public import XXZ.Plateau

/-!
# Finite Gaussian domination including total charge and the field conjugate to it
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mirror


open Matrix
variable {L : ℕ} {t K : ℝ} {ψ : Wave (Site L)}

theorem qz_eq (hm : mass ψ = 1) (x : Site L) :
    qz ψ x = pair (pureMoments ψ) x x - 1/2 := by
  rw [qz,spinZ,ev_sub,ev_smul,ev_one,hm,pair_pure]
  simp

theorem pair_eq (hm : mass ψ = 1) (x y : Site L) :
    (ev ψ (spinZ x * spinZ y)).re = joint (pureMoments ψ) x y -
      (1/2)*pair (pureMoments ψ) x x - (1/2)*pair (pureMoments ψ) y y + 1/4 := by
  rw [joint_pure,pair_pure,pair_pure]
  simp only [spinZ,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,ev_sub,ev_smul,ev_one,hm,Complex.sub_re,
    Complex.re_ofReal_mul,Complex.ofReal_re]
  ring

theorem parallel (ψ : Wave (Site L)) (a : Bool) :
    ∑ x : Site L, pair (pureMoments ψ) (x + project L (step a)) (x + project L (step a)) =
      totalN L (pureMoments ψ) :=
  Equiv.sum_comp (Equiv.addRight _) (fun x => pair (pureMoments ψ) x x)

theorem bare_energy (t K : ℝ) (hm : mass ψ = 1) :
    total (bare t K) ψ = energy t K (2*K) L ψ + K*(volume L/2) := by
  rw [← XY.Square.total_pure,XY.Square.total,XY.total,countPairs]
  simp only [total,bare,pair_eq hm,← pair_pure,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,parallel,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_bool,Nat.cast_ofNat]
  rw [Finset.sum_comm (s := Finset.univ (α := Bool)) (f := fun a x =>
      pair (pureMoments ψ) x (x + project L (step a))),
    Finset.sum_comm (s := Finset.univ (α := Bool)) (f := fun a x =>
      joint (pureMoments ψ) x (x + project L (step a)))]
  unfold totalN volume
  ring

theorem gaussian (ht : 0 ≤ t) (hk : 0 ≤ K) (h : Even (L+3)) (hm : mass ψ = 1) :
    -boxPressure t K (2*K) L * volume L + total (fee t K) ψ ≤ energy t K (2*K) L ψ := by
  obtain ⟨φ,hφ,hb⟩ := dominate h ht hk hm
  have he : total (cost 1 t K) ψ = total (bare t K) ψ - total (fee t K) ψ := by
    simp only [total,cost,levy,phase,fee,px,one_mul,Finset.sum_sub_distrib]
  rw [he,bare_energy _ _ hm,bare_energy _ _ hφ] at hb
  obtain ⟨ζ,hζ⟩ := exists_ground t K (2*K) L
  rw [hζ.pressure,neg_div,neg_neg,div_mul_cancel₀ _ (volume_pos _).ne']
  linarith [hζ.2 φ hφ]

end XY.Square.Mirror
