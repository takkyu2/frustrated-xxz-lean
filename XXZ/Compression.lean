module

public import XXZ.Gaussian

/-!
# Finite charge cost and a quadratic supporting parabola in the infinite system
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mirror


variable {L : ℕ} {t K : ℝ} {ψ : Wave (Site L)} {ω : State}

theorem fee_linear (ht : 0 ≤ t) (hk : 0 < K) (s : ℝ)
    (ψ : Wave (Site L)) (x y : Site L) :
    s/4*(qz ψ x + qz ψ y) - s^2/(32*K) ≤ fee t K ψ x y := by
  unfold fee
  have hn := mul_nonneg ht (sq_nonneg (px ψ x - px ψ y))
  apply le_trans _ (le_add_of_nonneg_left hn)
  field_simp
  nlinarith only [sq_nonneg (4*K*(qz ψ x + qz ψ y)-s)]

theorem total_fee (ht : 0 ≤ t) (hk : 0 < K) (s : ℝ) (hm : mass ψ = 1) :
    s*(totalN L (pureMoments ψ) - volume L/2) - s^2/(16*K)*volume L ≤
      total (fee t K) ψ := by
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
      fee_linear ht hk s ψ x (x + project L (step a)))))
  simp only [qz_eq hm,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    parallel,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_bool,Nat.cast_ofNat]
  unfold totalN volume
  exact le_of_eq (by ring)

theorem charge (ht : 0 ≤ t) (hk : 0 < K) (h : Even (L+3)) (hm : mass ψ = 1) :
    -boxPressure t K (2*K) L * volume L +
      4*K/volume L * (totalN L (pureMoments ψ) - volume L/2)^2 ≤ energy t K (2*K) L ψ := by
  refine le_trans (add_le_add le_rfl ?_) (gaussian ht hk.le h hm)
  refine le_trans (le_of_eq ?_) (total_fee ht hk
    (8*K*(totalN L (pureMoments ψ) - volume L/2)/volume L) hm)
  have hv := volume_pos L
  field_simp
  ring

theorem discrete (h : Even (L+3)) (m : ℤ) :
    |(m:ℝ) - volume L/2| ≤ ((m:ℝ) - volume L/2)^2 := by
  have he : Even (Fintype.card (Site L)) := by
    simp only [Site,Coord,Fintype.card_prod,ZMod.card]
    exact h.mul_right _
  obtain ⟨j,hj⟩ := he
  have hu : volume L/2 = (j:ℝ) := by unfold volume; rw [hj]; push_cast; ring
  rw [hu]
  by_cases hc : m = (j:ℤ)
  · simp [hc]
  have hd : m+1 ≤ (j:ℤ) ∨ (j:ℤ)+1 ≤ m := by omega
  have hl : (m:ℝ)+1 ≤ (j:ℝ) ∨ (j:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hd
  rcases hl with hy|hy
  · rw [abs_of_nonpos (by linarith)]
    nlinarith
  · rw [abs_of_nonneg (by linarith)]
    nlinarith

theorem gap (ht : 0 ≤ t) (hk : 0 < K) (h : Even (L+3)) :
    ChargeGap t K L (4*K/volume L) := by
  intro m ψ hn hm
  have he := charge ht hk h hm
  rw [totalN,count_eq _ _ hn,hm,mul_one] at he
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (discrete h m)
    (div_nonneg (by positivity) (volume_pos _).le))) he

theorem box_cap (ht : 0 ≤ t) (hk : 0 < K) (s : ℝ) (h : Even (L+3)) :
    boxPressure t K (2*K+s) L ≤ boxPressure t K (2*K) L + s/2 + s^2/(16*K) := by
  obtain ⟨ψ,hψ⟩ := exists_ground t K (2*K+s) L
  have he := gaussian ht hk.le h hψ.1
  have ht' := total_fee ht hk s hψ.1
  rw [hψ.pressure,div_le_iff₀ (volume_pos _),← XY.Square.total_pure,
    total_chemical _ _ (2*K),XY.Square.total_pure]
  linarith

theorem cap (ht : 0 ≤ t) (hk : 0 < K) (s : ℝ) :
    pressure t K (2*K+s) ≤ pressure t K (2*K) + s/2 + s^2/(16*K) := by
  have hu : Tendsto (fun i : ℕ => 2*i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => by show i ≤ 2*i+1; omega) tendsto_id
  apply le_of_tendsto_of_tendsto ((box_pressure_limit t K (2*K+s)).comp hu)
    ((((box_pressure_limit t K (2*K)).comp hu).add_const (s/2)).add_const (s^2/(16*K)))
  exact Eventually.of_forall fun i => box_cap ht hk s ⟨i+2,by dsimp; omega⟩

theorem fixed (ht : 0 ≤ t) (hk : 0 < K) : FixedDensity t K (2*K) (1/2) := by
  intro ω hw
  let s := 8*K*(rho ω - 1/2)
  have he := (hw.support (2*K+s)).trans (cap ht hk s)
  rw [add_sub_cancel_left] at he
  dsimp [s] at he
  field_simp at he
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := 2)
  exact le_antisymm (le_of_mul_le_mul_left (by nlinarith) (sq_pos_of_pos hk)) (sq_nonneg _)

end XY.Square.Mirror
