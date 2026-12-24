module

public import J1J2.FullCut

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix

namespace Sharp

variable {L : ℕ} {t K g : ℝ} {ψ : Wave (Site L)}

/-- Diagonally adjacent sites are on the same sublattice. -/
def sameFee (t K : ℝ) (ψ : Wave (Site L)) (x y : Site L) :=
  t*(px ψ x - px ψ y)^2 + K/2*(qz ψ x - qz ψ y)^2

def fullFee (t K g : ℝ) (ψ : Wave (Site L)) :=
  Mirror.total (fee t K) ψ - g * diagonals (sameFee t K ψ) false

theorem axial (t K : ℝ) (ψ : Wave (Site L)) (i j : Site L) :
    adjusted t K 1 ψ i j = bare t K ψ i j - fee t K ψ i j := by
  unfold adjusted fee
  ring

theorem diagonal (t K : ℝ) (ψ : Wave (Site L)) (i j : Site L) :
    adjusted (-t) K (-1) ψ i j = bare (-t) K ψ i j + sameFee t K ψ i j := by
  unfold adjusted sameFee
  ring

theorem adjusted_sum (t K : ℝ) (ψ : Wave (Site L)) :
    jointCost t K ψ = coupled t K ψ - 2*Mirror.total (fee t K) ψ +
      diagonals (sameFee t K ψ) false := by
  simp only [jointCost,Mirror.total,axial,diagonal,coupled,diagonals,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

theorem diag_zero (ht : 0 ≤ t) (hk : 0 ≤ K) {x y z : Site L}
    (hx : fee t K ψ x y = 0) (hy : fee t K ψ y z = 0) :
    sameFee t K ψ x z = 0 := by
  unfold sameFee
  apply le_antisymm _ (by positivity)
  unfold fee at hx hy
  linarith only [hx,hy,mul_nonneg ht (sq_nonneg (px ψ x - 2*px ψ y + px ψ z)),
    mul_nonneg hk (sq_nonneg (qz ψ x + 2*qz ψ y + qz ψ z))]

theorem vanishing (ht : 0 ≤ t) (hk : 0 ≤ K)
    (h : ∀ a x, fee t K ψ x (x+shift L a) = 0) :
    jointCost t K ψ = coupled t K ψ := by
  have hx (x : Site L) :
      sameFee t K ψ x (x+shift L false+shift L true) = 0 :=
    diag_zero ht hk (h false x) (h true _)
  have hy (x : Site L) :
      sameFee t K ψ (x+shift L true) (x+shift L false) = 0 := by
    apply diag_zero ht hk _ (h false x)
    have he := h true x
    unfold fee at *
    linarith only [he]
  rw [adjusted_sum]
  unfold shift at *
  simp only [Mirror.total,diagonals,shift,Bool.not_false,h,hx,hy,Finset.sum_const_zero,
    mul_zero,sub_zero,add_zero]

theorem fee_scale (a t K : ℝ) (ψ : Wave (Site L)) :
    Mirror.total (fee (a*t) (a*K)) ψ = a*Mirror.total (fee t K) ψ := by
  simp only [Mirror.total,fee,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Simultaneous transverse and longitudinal Gaussian comparison holds for 0 ≤ g < 1/2,
subtracting the diagonal squared differences in both fields from the axial penalty. -/
theorem gaussian (h : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (hu : g < 1/2) (hm : mass ψ = 1) :
    ∃ φ : Wave (Site L), mass φ = 1 ∧
      finiteEnergy t K g φ + fullFee t K g ψ ≤ finiteEnergy t K g ψ := by
  have hc : 0 < 1-2*g := by linarith
  have hf : Continuous (fun φ : Wave (Site L) => g * jointCost t K φ) := by
    have hv := @continuous_ev (Site L) inferInstance
    unfold jointCost diagonals Mirror.total adjusted bare px qz
    fun_prop
  have hd (a u φ) (hφ : mass φ = 1) :
      change (line h a u) φ (fun w => g * jointCost t K w) ≤ 0 := by
    have ha := mul_nonpos_of_nonneg_of_nonpos hg (jointCost_decreases h a u ht hk φ hφ)
    unfold change at *
    linarith only [ha]
  obtain ⟨φ,hφ,hzero,he⟩ := with_extra h (mul_nonneg hc.le ht) (mul_nonneg hc.le hk) hf hd hm
  have hq (a x) : fee t K φ x (x+shift L a) = 0 := by
    have hh := hzero a x
    simp only [levy,Mirror.phase,one_mul] at hh
    apply (mul_eq_zero.mp (show (1-2*g)*fee t K φ x (x+shift L a) = 0 by
      unfold fee px
      linarith only [hh])).resolve_left hc.ne'
  rw [vanishing ht hk hq,split_energy,adjusted_sum,fee_scale] at he
  refine ⟨φ,hφ,?_⟩
  rw [fullFee,← split_energy t K g ψ]
  linarith only [he]

end Sharp
end FrustratedXXZ
