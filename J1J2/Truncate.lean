module

public import J1J2.ScalarCut

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {L n : ℕ} {x T r A B C W ε : ℝ} {F : Finset Cell} {f : Cell → ℝ}

def transformSum (n L : ℕ) (f : Cell → ℝ) :=
  (∑ p : Site L, symbol n (gamma p) * fejer (laplace f) p) / volume L

theorem laplace_bound (hf : ∀ x, |f x| ≤ 1) (x : Cell) : |laplace f x| ≤ 2 := by
  have he (y) := abs_le.mp (hf y)
  unfold laplace
  rw [abs_le]
  constructor <;> linarith only [he x, he (x + step false),he (x - step false),
    he (x + step true),he (x - step true)]

theorem transform_walk (he : ∀ x, f (-x) = f x) (n L : ℕ) :
    transformSum n L f =
      ∑ i ∈ range n, walk (localAverage L (laplace f)) (i+1) 0 := by
  simp only [transformSum,symbol,series,mul_sum,sum_mul,← pow_succ']
  rw [sum_comm]
  simp only [spectral_origin (laplace_even he),← mul_sum]
  exact mul_div_cancel_left₀ _ (volume_pos L).ne'

theorem transform_limit (he : ∀ x, f (-x) = f x) (hf : ∀ x, |f x| ≤ 1) (n : ℕ) :
    Tendsto (fun L => transformSum n L f) atTop (𝓝 (near f - walk f (n+1) 0)) := by
  have hv : ∑ i ∈ range n, walk (laplace f) (i+1) 0 = near f - walk f (n+1) 0 := by
    simp only [walk_laplace]
    rw [sum_range_sub' (fun i => walk f (i+1) 0),walk_one he]
  simp only [transform_walk he,← hv]
  exact tendsto_finsetSum _ fun i _ => (walk_continuous (i+1) 0).continuousAt.tendsto.comp
    (localAverage_limit (laplace_bound hf))

theorem window_lower (he : ∀ x, f (-x) = f x) (hf : ∀ x, |f x| ≤ 1)
    (h : Positive f) (hp : Even n) (F : Finset Cell) (hc : 0 ≤ C)
    (hw : ∀ {L} (p : Site L), 1-Momentum.test F p ≤ C * (1-gamma p)) :
    walk f (n+1) 0 - Gram.square f F ≤ C/((n:ℝ)+1)*f 0 := by
  let d := C/((n:ℝ)+1)
  have hb (L : ℕ) :
      walk (localAverage L f) (n+1) 0 - Gram.square (localAverage L f) F ≤
        d * localAverage L f 0 := by
    have ho : ∑ p : Site L, fejer f p = volume L * localAverage L f 0 := by
      simpa only [pow_zero,one_mul,walk] using spectral_origin he L 0
    have hh := sum_le_sum (s:=univ) fun (p : Site L) _ =>
      mul_le_mul_of_nonneg_right
        (mode_lower (gamma_hi p) hp hc (test_nonneg F p) (hw p)) (fejer_pos h p)
    simp only [sub_mul,sum_sub_distrib,spectral_origin he,spectral_window he,← mul_sum,ho] at hh
    apply le_of_mul_le_mul_left _ (volume_pos L)
    change _ ≤ d * _ at hh
    linarith only [hh]
  have hu := localAverage_limit hf
  have hv : Continuous (fun f => Gram.square f F) := by
    unfold Gram.square Gram.cross
    fun_prop
  exact le_of_tendsto_of_tendsto
    (((walk_continuous (n+1) 0).continuousAt.tendsto.comp hu).sub
      (hv.continuousAt.tendsto.comp hu))
    ((tendsto_pi_nhds.mp hu 0).const_mul d) (Eventually.of_forall hb)

end FrustratedXXZ
