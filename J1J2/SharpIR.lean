module

public import J1J2.SharpGraph
public import J1J2.DyadicSquare

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Sharp

open XY XY.Square XY.Square.Instrument XY.Square.Switch Neel Finset Matrix

variable {ω η : State}

variable {I O : Type} [Fintype I] [Fintype O]

theorem bilinear (h : Top (1/2) η)
    (a : Bool) (i : I ↪ Cell) (j : O ↪ Cell) (u : I → ℝ) (w : O → ℝ) :
    4 * edgeSum (kernel false (XY.phase Complex.I η)) a i j u w ≤
      4 * total η * (∑ x, (u x)^2) + (∑ y, (w y)^2) := by
  obtain ⟨s,hs,v,p,hv,hi,hj,ha⟩ := region i j a
  have : Nonempty s := hs.to_subtype
  have he := response_estimate h (grid_lattice s) hv u (spread p w)
  rw [correlate false (grid_lattice s) (minimizer h).1 (1/2) 1 i j u w a v p hi hj ha,
    spread_square] at he
  norm_num [Instrument.weight] at he
  exact he

/-- At the isotropic reference point, keep the actual oscillator strength
of the transverse component orthogonal to the polarization. -/
theorem infrared (h : Top (1/2) η) :
    Bound (kernel false (XY.phase Complex.I η)) (total η) := by
  intro A B _ _ a i j u w
  let s := edgeSum (kernel false (XY.phase Complex.I η)) a i j u w
  let y := ∑ x, (w x)^2
  have hy : 0 ≤ y := sum_nonneg fun _ _ => sq_nonneg _
  change s^2 ≤ _ * y
  by_cases hz : y = 0
  · have he (x) : w x = 0 := by
      have hh := (sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg (w z))).mp hz x (mem_univ _)
      exact eq_zero_of_pow_eq_zero hh
    simp [s,edgeSum,he,hz]
  have he := bilinear h a i j (fun x => y*u x) (fun z => (2*s)*w z)
  have h1 : edgeSum (kernel false (XY.phase Complex.I η)) a i j
      (fun x => y*u x) (fun z => 2*s*w z) = y*(2*s)*s := by
    conv_rhs => rhs; unfold s
    simp only [edgeSum,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h1] at he
  simp only [mul_pow,← mul_sum] at he
  change _ ≤ _ + _ * y at he
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hy (Ne.symm hz))
  linarith only [he]

theorem error (h : Top (1/2) η) (hb : Cusp.bonus η ≤ 1/10000) :
    boxMoment false 73 (XY.phase Complex.I η) - bySpin η ≤ 3*(1021/2500)/(2*76) := by
  have ht : total η ≤ 15001/30000 := by linarith only [hb,total_le h]
  have hn : 0 ≤ total η := sum_nonneg fun a _ => nonneg h a
  have hr : Dyadic.Rate (total η) (1021/2500) (73+3) := by
    apply Dyadic.rate <;> norm_num <;> linarith only [ht]
  have he := Dyadic.estimate (infrared h) (kernel_pos false (minimizer h).1)
    hn (by norm_num : (0:ℝ) ≤ 1021/2500) hr (by decide) (site_inside 73) (site_card 73)
  norm_num only [Nat.cast_add,Nat.cast_ofNat] at he
  exact he.trans_eq (by ring)

end FrustratedXXZ.Sharp
