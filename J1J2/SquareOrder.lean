module

public import J1J2.Adjusted

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

variable {L n : ℕ} {x y r g K : ℝ} {p : Site L} {ω : State}

structure Moments (X Y Z : ℝ) : Prop where
  xlo : 5373/10000 ≤ X
  xhi : X ≤ 5380/10000
  ylo : 3738/10000 ≤ Y
  yhi : Y ≤ 3745/10000
  zlo : 2762/10000 ≤ Z
  zhi : Z ≤ 2783/10000

theorem limits : ∀ᶠ n in atTop,
    Moments (view n .constant) (view n .first) (2*view n .diagonal-view n .constant) := by
  have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by simp only [id]; omega) tendsto_id
  suffices h : ∀ᶠ n in atTop, Moments (amount .constant n) (amount .first n)
      (2*amount .diagonal n-amount .constant n) from ht.eventually h
  filter_upwards [band_zero.bounds,band_first.bounds,band_diag.bounds] with n hx hy hz
  norm_num at hx hy hz
  constructor <;> linarith only [hx,hy,hz]

/-- A certificate needs to cover the three bounded moments, independently of the state. -/
theorem square_order {β : ℝ} (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) (hr : 0 < r)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω)
    (hc : ∀ X Y Z : ℝ, Moments X Y Z →
      bill K g r (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) X Y Z ≤
        4*r*((1/4+2*cNN ω+cDiag ω)/4 - β)) : β ≤ bx ω := by
  have hp : Pays square (adjust g) ω K g r (4*r*((1/4+2*cNN ω+cDiag ω)/4 - β)) := by
    filter_upwards [limits] with n hn
    exact ⟨fun i => 2*i,billAt n ω K g r,
      tendsto_atTop_mono (f:=id) (fun i => by simp only [id]; omega) tendsto_id,
      adjusted_limit hb K g r n,hc _ _ _ hn⟩
  have ho := hp.order square_weight (adjust_price hg hu) hk hg hu hr hw (window_limit hw.1 hb)
  rw [mul_div_cancel_left₀ _ (by positivity : (4:ℝ)*r ≠ 0)] at ho
  linarith only [ho]


end TorusFee
end FrustratedXXZ
