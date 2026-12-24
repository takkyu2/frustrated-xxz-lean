module

public import XXZ.SpinFace

/-!
# The local three-vector and the two real rotation planes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Neel

open CellOrder Finset Matrix

variable {L : ℕ} {t K μ a b c d : ℝ} {ω η ξ : State} {x y : Cell}
  {w v : Word Cell} {z : ℂ}

def sx (ω : State) (x : Cell) := (ω [(x,false)]).re
def sy (ω : State) (x : Cell) := (ω [(x,false)]).im
def sz (ω : State) (x : Cell) := stagger x * ((corr ω x x).re - 1/2)

theorem phase_b (z : ℂ) (ω : State) (x : Cell) :
    phase z ω [(x,false)] = z * ω [(x,false)] := by
  simp [phase,rotate,wordPhase]

theorem phase_z (hz : ‖z‖ = 1) (ω : State) (x : Cell) : sz (phase z ω) x = sz ω x := by
  unfold sz corr
  rw [phase_neutral hz _ _ (by simp [charge])]

theorem gauge_b (ω : State) (x : Cell) :
    gauge ω [(x,false)] = signAt x * ω [(x,false)] := by
  simp [gauge,rotate,wordPhase]

theorem spin_n (hs : a^2+b^2=1) (h : Local ω) (x : Cell) :
    (corr (spin a b ω) x x).re =
    a^2*(corr ω x x).re + b^2*(1-(corr ω x x).re) + a*b*(2*sx ω x) := by
  let f : Cell ↪ Cell := ⟨_,plane.inj x⟩
  have hv : Local (pull f ω) := h.valid.restrict _
  have he := spin_number hv hs
  have hg : spin a b (pull f ω) = pull f (spin a b ω) := funext (fun _ => (spin_relabel ..).symm)
  rw [hg] at he
  have hf : f 0 = x := add_zero x
  simpa only [rho,amplitude,sx,corr,pull,relabel_cons,relabel_nil,hf] using he

theorem spin_b (h : Local ω) (a b : ℝ) (x : Cell) :
    spin a b ω [(x,false)] = (a:ℂ)^2 * ω [(x,false)] - (b:ℂ)^2 * conj (ω [(x,false)]) +
      (a:ℂ)*b*(1-2*((corr ω x x).re:ℂ)) := by
  have hv : ω [(x,true)] = conj (ω [(x,false)]) := h.valid.conj [(x,false)]
  rw [← real_n h]
  simp [spin,prependWord,hv,h.valid.unit,corr]

theorem meridian_x (h : Local ω) (a b : ℝ) (x : Cell) :
    sx (meridian a b ω) x = cosine a b * sx ω x - sine a b * sz ω x := by
  rw [sx,meridian,gauge_b,spin_b (gauge_local h),gauge_b,gauge_diag]
  simp [signAt,← Complex.ofReal_pow,Complex.mul_im,Complex.mul_re,sx,sz,sine,cosine]
  linear_combination ((a^2-b^2)*(ω [(x,false)]).re) * stagger_unit x

theorem meridian_y (hs : a^2+b^2=1) (h : Local ω) (x : Cell) :
    sy (meridian a b ω) x = sy ω x := by
  rw [sy,meridian,gauge_b,spin_b (gauge_local h),gauge_b,gauge_diag]
  simp [signAt,← Complex.ofReal_pow,Complex.mul_im,Complex.mul_re,sy]
  linear_combination ((a^2+b^2)*(ω [(x,false)]).im) * stagger_unit x + (ω [(x,false)]).im * hs

theorem meridian_z (hs : a^2+b^2=1) (h : Local ω) (x : Cell) :
    sz (meridian a b ω) x = sine a b * sx ω x + cosine a b * sz ω x := by
  rw [sz,meridian,gauge_diag,spin_n hs (gauge_local h),gauge_diag,sx,gauge_b,signAt,
    Complex.re_ofReal_mul]
  unfold sx sz sine cosine
  linear_combination (2*a*b*(ω [(x,false)]).re) * stagger_unit x + stagger x / 2 * hs

end Neel

end XY.Square
