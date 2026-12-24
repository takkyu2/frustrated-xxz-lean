module

public import J1J2.MomentOrder
public import J1J2.OctContact

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Packet

open TorusFee TorusFee.Moment Sharp Octet

variable {ω : State} {K g r c d e f x y Q : ℝ}

/-- Direction-averaged squared Fourier transform of the eight-site filter supported on a bond and its six outer neighbors. -/
def filterW (x y : ℝ) := (64*x^3+24*x^2-28*x*y-11*x+1)/50

def part (x y : ℝ) := (1+x)*(-1+4*x+2*y)^2

theorem part_bounds (hx : -1 ≤ x) (hX : x ≤ 1) (hy : -1 ≤ y) (hY : y ≤ 1) :
    0 ≤ part x y ∧ part x y ≤ 50 := by
  unfold part
  refine ⟨mul_nonneg (by linarith) (sq_nonneg _),?_⟩
  rcases le_total x 0 with h|h
  · have hh : (-1+4*x+2*y)^2 ≤ 49 := by
      linarith only [mul_nonneg (by linarith : 0 ≤ 7+(-1+4*x+2*y))
        (by linarith : 0 ≤ 7-(-1+4*x+2*y))]
    linarith only [mul_le_mul (by linarith : 1+x ≤ 1) hh (sq_nonneg _) zero_le_one]
  have hh : (-1+4*x+2*y)^2 ≤ 25 := by
    linarith only [mul_nonneg (by linarith : 0 ≤ 5+(-1+4*x+2*y))
      (by linarith : 0 ≤ 5-(-1+4*x+2*y))]
  linarith only [mul_le_mul (by linarith : 1+x ≤ 2) hh (sq_nonneg _) (by norm_num)]

theorem weight : Weight filterW := by
  intro L p
  have hl (a : Bool) : -1 ≤ cosP p a := by
    rw [cosP_eq]; exact Real.neg_one_le_cos _
  have hu (a : Bool) : cosP p a ≤ 1 := by
    rw [cosP_eq]; exact Real.cos_le_one _
  have h1 := part_bounds (hl false) (hu false) (hl true) (hu true)
  have h2 := part_bounds (hl true) (hu true) (hl false) (hu false)
  unfold part at h1 h2
  unfold filterW gamma nu
  constructor <;> linarith only [h1,h2]

def contactW (f : Cell → ℝ) :=
  (64*walk f 3 0+24*walk f 2 0 -
    14*(walk f 1 (diagStep false)+walk f 1 (diagStep true)) -11*walk f 1 0 + walk f 0 0)/50

theorem view {f : Cell → ℝ} (he : ∀ y, f (-y) = f y) (L : ℕ) :
    read filterW f L = contactW (localAverage L f) := by
  have hh (p : Site L) : filterW (gamma p) (nu p)*fejer f p =
      (64*(gamma p^3*fejer f p)+24*(gamma p^2*fejer f p) -
        14*(toneCos p (diagStep false)*(gamma p^1*fejer f p)+
          toneCos p (diagStep true)*(gamma p^1*fejer f p)) -
        11*(gamma p^1*fejer f p)+gamma p^0*fejer f p)/50 := by
    rw [← add_mul,diag_cos,filterW]
    ring
  simp only [TorusFee.read,hh,← sum_div,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,toneCos,
    spectral_origin he,spectral_walk he,contactW]
  rw [div_eq_iff (volume_pos L).ne']
  ring

theorem limit (h : TI ω) :
    Tendsto (read filterW (transverseKernel ω)) atTop
      (𝓝 (contactW (transverseKernel ω))) := by
  have hc : Continuous contactW := by
    have ht := walk_continuous
    unfold contactW
    exact ((((ht 3 0).const_mul 64).add ((ht 2 0).const_mul 24)).sub
      (((ht 1 (diagStep false)).add (ht 1 (diagStep true))).const_mul 14)).sub
      ((ht 1 0).const_mul 11) |>.add (ht 0 0) |>.div_const 50
  exact (hc.continuousAt.tendsto.comp (localAverage_limit (kernel_le false h))).congr
    fun L => (view (kernel_even (kernel_pos false h)) L).symm

end Packet
end FrustratedXXZ
