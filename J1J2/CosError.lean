module

public import J1J2.SignedWave
public import J1J2.ModeSymmetry

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Sharp

variable {L : ℕ} {f : Cell → ℝ} {x : Cell} {p : Site L} {K g ε r : ℝ} {ω : State}

def centered (x : Cell) (f : Cell → ℝ) (y : Cell) :=
  (f (y+x) + f (y-x))/2

theorem centered_even (he : ∀ y, f (-y) = f y) (x y) :
    centered x f (-y) = centered x f y := by
  unfold centered
  rw [show -y+x = -(y-x) by abel,show -y-x = -(y+x) by abel,he,he,add_comm]

theorem centered_le (hf : ∀ y, |f y| ≤ 1) (x y) : |centered x f y| ≤ 1 := by
  unfold centered
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
  linarith only [abs_add_le (f (y+x)) (f (y-x)),hf (y+x),hf (y-x)]

theorem centered_twice (x : Cell) (f : Cell → ℝ) (y) :
    centered x (centered x f) y = (f y + centered (x+x) f y)/2 := by
  simp only [centered,add_sub_cancel_right,sub_add_cancel,← add_assoc,← sub_sub]
  ring

/-- Local Gram positivity holds after applying the centered real difference operator on both legs. -/
theorem square_positive (h : Positive f) (x : Cell) (r : ℝ) :
    Positive (fun y => centered x (centered x f) y - 2*r*centered x f y + r^2 * f y) := by
  intro I _ i u
  let j (a : I × Fin 3) := i a.1 + (![0,x,-x] : Fin 3 → Cell) a.2
  let w (a : I × Fin 3) := u a.1 * (![-r,1/2,1/2] : Fin 3 → ℝ) a.2
  refine (h j w).trans_eq ?_
  simp only [shape,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have hs (p q : Cell) : i b+p-(i a+q) = i b-i a+(p-q) := by abel
  simp only [j,w,Fin.sum_univ_three,hs,centered_twice]
  simp [centered,sub_eq_add_neg]
  ring

theorem centered_psd (h : Positive f) (x : Cell) (p : Site L) (r : ℝ) :
    0 ≤ fejer (centered x (centered x f)) p - 2*r*fejer (centered x f) p +
      r^2*fejer f p := by
  refine (fejer_pos (square_positive h x r) p).trans_eq ?_
  simp only [fejer,← mul_div_assoc,← sub_div,← add_div,mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def cosVariance (x : Cell) (f : Cell → ℝ) (p : Site L) :=
  fejer (centered x (centered x f)) p - 2*toneCos p x*fejer (centered x f) p +
    toneCos p x ^ 2 * fejer f p

theorem abs_error (h : Positive f) (x : Cell) (p : Site L) (hε : 0 < ε) :
    2*ε*|fejer (centered x f) p - toneCos p x * fejer f p| ≤
      cosVariance x f p + ε^2 * fejer f p := by
  unfold cosVariance
  rw [← abs_of_pos (by positivity : 0 < 2*ε),← abs_mul,abs_le]
  constructor
  · linarith only [centered_psd h x p (toneCos p x-ε)]
  · linarith only [centered_psd h x p (toneCos p x+ε)]

theorem total_mass (he : ∀ y, f (-y) = f y) (L : ℕ) :
    ∑ p : Site L, fejer f p = volume L * f 0 := by
  have hh := fejer_words he L 0
  have hu : localAverage L f 0 = f 0 := by
    simp only [localAverage,show project L 0 = 0 by simp [project],add_zero,sub_self,block_const]
  simpa only [show project L 0 = 0 by simp [project],tone_zero,Complex.one_re,one_mul,hu] using hh

theorem tone_sq (p : Site L) (x : Cell) :
    toneCos p x ^ 2 = (1+toneCos p (x+x))/2 := by
  rw [toneCos,toneCos,sq,cos_mul,sub_self,tone_zero,Complex.one_re,project_add]

theorem cosVariance_sum (he : ∀ y, f (-y) = f y) (x : Cell) (L : ℕ) :
    (∑ p : Site L, cosVariance x f p)/volume L =
      centered x (centered x f) 0 - 2*localAverage L (centered x f) x +
        (f 0+localAverage L f (x+x))/2 := by
  have hc := centered_even he x
  simp only [cosVariance,tone_sq]
  simp only [mul_assoc (2:ℝ),div_mul_eq_mul_div,add_mul,one_mul,
    sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,toneCos,fejer_words hc,fejer_words he,
    total_mass (centered_even hc x),total_mass he]
  rw [div_eq_iff (volume_pos L).ne']
  ring

theorem cosVariance_limit (he : ∀ y, f (-y) = f y) (hf : ∀ y, |f y| ≤ 1) (x : Cell) :
    Tendsto (fun L => (∑ p : Site L, cosVariance x f p)/volume L) atTop (𝓝 0) := by
  have ha := tendsto_pi_nhds.mp (localAverage_limit (centered_le hf x)) x
  have hb := tendsto_pi_nhds.mp (localAverage_limit hf) (x+x)
  simp only [cosVariance_sum he]
  have hz : centered x (centered x f) 0 - 2*centered x f x + (f 0+f (x+x))/2 = 0 := by
    rw [centered_twice]
    simp only [centered,zero_add,zero_sub,he,sub_self]
    ring
  conv_rhs => rw [← hz]
  exact ((ha.const_mul 2).const_sub _).add ((hb.const_add _).div_const _)

def meanError (f : Cell → ℝ) (x : Cell) (L : ℕ) :=
  (∑ p : Site L, |fejer (centered x f) p - toneCos p x * fejer f p|)/volume L

theorem meanError_limit (h : Positive f) (he : ∀ y, f (-y) = f y)
    (hf : ∀ y, |f y| ≤ 1) (x : Cell) :
    Tendsto (meanError f x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(cosVariance_limit he hf x).eventually
    (gt_mem_nhds (by positivity : 0 < ε^2))] with L hL
  have hv : 0 < volume L := volume_pos L
  have ha := sum_le_sum (s:=univ) fun (p : Site L) _ => abs_error h x p hε
  rw [← mul_sum,sum_add_distrib,← mul_sum,total_mass he] at ha
  have h0 := (abs_le.mp (hf 0)).2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold meanError; positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*ε by positivity)
  unfold meanError
  rw [← mul_div_assoc,div_lt_iff₀ hv]
  have hb := (div_lt_iff₀ hv).mp hL
  linarith only [hb,ha,mul_le_mul_of_nonneg_left h0 (show 0 ≤ ε^2*volume L by positivity)]

end Sharp
end FrustratedXXZ
