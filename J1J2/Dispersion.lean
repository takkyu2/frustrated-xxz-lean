module

public import J1J2.CosError

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Sharp

variable {L : ℕ} {f : Cell → ℝ} {x : Cell} {p : Site L} {K g ε r : ℝ} {ω : State}

def stiffness (g x y : ℝ) := 1-x-g*(1-y)

def deviation (f : Cell → ℝ) (d : Bool → Cell) (p : Site L) :=
  (|fejer (centered (d false) f) p - toneCos p (d false) * fejer f p| +
   |fejer (centered (d true) f) p - toneCos p (d true) * fejer f p|)/2

def seamError (f : Cell → ℝ) (g : ℝ) (p : Site L) :=
  deviation f step p + g * deviation f diagStep p

theorem deviation_limit (h : Positive f) (he : ∀ y, f (-y) = f y)
    (hf : ∀ y, |f y| ≤ 1) (d : Bool → Cell) :
    Tendsto (fun L => (∑ p : Site L, deviation f d p)/volume L) atTop (𝓝 0) := by
  have hs := ((meanError_limit h he hf (d false)).add
    (meanError_limit h he hf (d true))).div_const 2
  simp only [meanError,← add_div,zero_add,zero_div] at hs
  simp only [deviation,← sum_div,sum_add_distrib,div_right_comm _ (2:ℝ) (volume _)]
  exact hs

theorem seamError_limit (h : Positive f) (he : ∀ y, f (-y) = f y)
    (hf : ∀ y, |f y| ≤ 1) (g : ℝ) :
    Tendsto (fun L => (∑ p : Site L, seamError f g p)/volume L) atTop (𝓝 0) := by
  have hs := (deviation_limit h he hf step).add
    ((deviation_limit h he hf diagStep).const_mul g)
  simpa only [seamError,sum_add_distrib,← mul_sum,add_div,mul_div_assoc,mul_zero,zero_add] using hs

theorem fejer_layer (d : Bool → Cell) (f : Cell → ℝ) (p : Site L) :
    fejer (derivLayer d f) p = fejer f p -
      (fejer (centered (d false) f) p + fejer (centered (d true) f) p)/2 := by
  simp only [fejer]
  rw [← add_div,div_right_comm _ (volume L) 2,← sub_div]
  congr 1
  simp only [← sum_add_distrib,sum_div,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold centered derivLayer; ring

theorem one_deviation (d : Bool → Cell) (f : Cell → ℝ) (p : Site L) :
    |fejer (derivLayer d f) p -
      (1-(toneCos p (d false)+toneCos p (d true))/2)*fejer f p| ≤ deviation f d p := by
  rw [fejer_layer,abs_le]
  unfold deviation
  have hs a := abs_le.mp (le_refl
    |fejer (centered (d a) f) p - toneCos p (d a)*fejer f p|)
  constructor <;> linarith only [(hs false).1,(hs true).1,(hs false).2,(hs true).2]

theorem difference_le (hg : 0 ≤ g) (f : Cell → ℝ) (p : Site L) :
    stiffness g (gamma p) (nu p)*fejer f p ≤
      (fejer (laplace f) p - g * fejer (derivLayer diagStep f) p) + seamError f g p := by
  have ha := (abs_le.mp (one_deviation step f p)).1
  change -deviation f step p ≤ fejer (laplace f) p - (1-gamma p)*fejer f p at ha
  have hd := (abs_le.mp (one_deviation diagStep f p)).2
  rw [diag_cos] at hd
  unfold stiffness seamError
  linarith only [ha,mul_le_mul_of_nonneg_left hd hg]

theorem lower_grad (p : Site L) :
    4*(1-nu p) - leak (fun _ => 1) diagStep L ≤ gradient diagStep p := by
  have h := edge_le diagStep (fun _ => -1) (fun _ => 1) p
  have hz : edgeEnergy diagStep (fun _ => -1) (fun _ => 1) p = -gradient diagStep p := by
    simp only [gradient,edgeEnergy,← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hz,Fintype.sum_bool] at h
  linarith only [h,diag_cos p]

def momentCost (ω : State) (K g : ℝ) (p : Site L) :=
  (band ω (1/2) K step p + g * band ω (-(1/2)) K diagStep p) / 4

def remainder (ω : State) (K g : ℝ) (L : ℕ) :=
  (leak (waveCost ω (1/2) K ∘ step) step L +
   g*leak (waveCost ω (-(1/2)) K ∘ diagStep) diagStep L +
   leak (fun _ => -1) step L + g * leak (fun _ => 1) diagStep L)/4

theorem remainder_limit (ω K g) : Tendsto (remainder ω K g) atTop (𝓝 0) := by
  have h := ((((leak_limit (waveCost ω (1/2) K ∘ step) step).add
    ((leak_limit (waveCost ω (-(1/2)) K ∘ diagStep) diagStep).const_mul g)).add
    (leak_limit (fun _ => -1) step)).add ((leak_limit (fun _ => 1) diagStep).const_mul g)).div_const 4
  unfold remainder
  simpa only [mul_zero,add_zero,zero_div] using h

theorem remainder_nonneg (ω K) (hg : 0 ≤ g) (L) : 0 ≤ remainder ω K g L :=
  div_nonneg (add_nonneg (add_nonneg (add_nonneg (leak_nonneg ..)
    (mul_nonneg hg (leak_nonneg ..))) (leak_nonneg ..)) (mul_nonneg hg (leak_nonneg ..)))
    (by norm_num)

theorem seamError_nonneg (f : Cell → ℝ) (hg : 0 ≤ g) (p : Site L) :
    0 ≤ seamError f g p := by unfold seamError deviation; positivity

theorem window (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : Minimizer (1/2) K g ω) (p : Site L) (hr : 0 ≤ r) :
    4*r*(stiffness g (gamma p) (nu p)*fejer (transverseKernel ω) p -
      seamError (transverseKernel ω) g p) ≤
    momentCost ω K g p + remainder ω K g L +
      r^2*(stiffness g (gamma p) (nu p) + remainder ω K g L) := by
  have he := difference_le hg (transverseKernel ω) p
  have h := wave_response hk hg hu hw p r
  have ha := upper_band ω (1/2) K step p
  have hd := upper_band ω (-(1/2)) K diagStep p
  have hi : gradient step p ≤ 4*(1-gamma p) + leak (fun _ => -1) step L := gradient_le p
  have he' := leak_nonneg (fun _ => -1) step L
  have hf' := leak_nonneg (fun _ => 1) diagStep L
  have ha' := leak_nonneg (waveCost ω (1/2) K ∘ step) step L
  have hd' := leak_nonneg (waveCost ω (-(1/2)) K ∘ diagStep) diagStep L
  unfold momentCost remainder stiffness
  unfold stiffness at he
  linarith only [h,mul_le_mul_of_nonneg_left he hr,ha,mul_le_mul_of_nonneg_left hd hg,
    mul_le_mul_of_nonneg_left hi (sq_nonneg r),
    mul_le_mul_of_nonneg_left (lower_grad p) (mul_nonneg hg (sq_nonneg r)),he',
    mul_nonneg hg hf',mul_nonneg (sq_nonneg r) ha',
    mul_nonneg (sq_nonneg r) (mul_nonneg hg hd')]

end Sharp
end FrustratedXXZ
