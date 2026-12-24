module

public import J1J2.AxialPower
public import J1J2.Adjusted
public import J1J2.Walk

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

variable {L n : ℕ} {x y r g K : ℝ} {p : Site L} {ω : State}

def contact (f : Cell → ℝ) := (walk f 2 0 + walk f 3 0)/2

theorem contact_read {f : Cell → ℝ} (he : ∀ y, f (-y) = f y) (L : ℕ) :
    read axial f L = contact (localAverage L f) := by
  simp only [read,axial,contact,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,
    spectral_origin he]
  rw [div_eq_iff (volume_pos L).ne']
  ring

theorem contact_limit (hw : TI ω) :
    Tendsto (read axial (transverseKernel ω)) atTop (𝓝 (contact (transverseKernel ω))) := by
  have hc : Continuous contact := ((walk_continuous 2 0).add
    (walk_continuous 3 0)).div_const 2
  refine (hc.continuousAt.tendsto.comp (localAverage_limit (kernel_le false hw))).congr
    (fun L => ?_)
  exact (contact_read (kernel_even (kernel_pos false hw)) L).symm

theorem axial_eq (n : ℕ) :
    view n .axial = value (2*n+1) axialMass ∧
    view n .axialFirst = value (2*n+1) (fun j => axialMass (j+1)) ∧
    view n .axialDiag = value (2*n+1) axialSide := by
  unfold view amount value
  refine ⟨?_,?_,?_⟩ <;> apply sum_congr rfl <;> intro i _ <;> rw [unit_eq]

def axialBill (n : ℕ) (ω : State) (K g r : ℝ) :=
  bill K g r (cNN ω) (dNN ω) (cDiag ω) (dDiag ω)
    (view n .axial) (view n .axialFirst) (2*view n .axialDiag-view n .axial)

theorem axial_limit (hb : Balanced ω) (K g r : ℝ) (n : ℕ) :
    Tendsto (fun i => integral n (2*i) axial (adjust g) ω K g r)
      atTop (𝓝 (axialBill n ω K g r)) := by
  apply priced_limit _ _ _ _ hb
  rw [(axial_eq n).1,(axial_eq n).2.1,(axial_eq n).2.2]
  exact axial_polynomial (2*n)

structure AxialMoments (X Y Z : ℝ) : Prop where
  xlo : 3554/10000 ≤ X
  xhi : X ≤ 3557/10000
  ylo : 2840/10000 ≤ Y
  yhi : Y ≤ 2844/10000
  zlo : 2533/10000 ≤ Z
  zhi : Z ≤ 2542/10000

theorem axial_limits : ∀ᶠ n in atTop,
    AxialMoments (view n .axial) (view n .axialFirst) (2*view n .axialDiag-view n .axial) := by
  have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by simp only [id]; omega) tendsto_id
  suffices h : ∀ᶠ n in atTop, AxialMoments (amount .axial n) (amount .axialFirst n)
      (2*amount .axialDiag n-amount .axial n) from ht.eventually h
  filter_upwards [band_axial.bounds,band_axialFirst.bounds,band_axialDiag.bounds] with n hx hy hz
  norm_num at hx hy hz
  constructor <;> linarith only [hx,hy,hz]

/-- A certificate needs to cover the three bounded moments, independently of the state. -/
theorem axial_order {β : ℝ} (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) (hr : 0 < r)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω)
    (hc : ∀ X Y Z : ℝ, AxialMoments X Y Z →
      bill K g r (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) X Y Z ≤
        4*r*(contact (transverseKernel ω) - β)) : β ≤ bx ω := by
  have hp : Pays axial (adjust g) ω K g r (4*r*(contact (transverseKernel ω) - β)) := by
    filter_upwards [axial_limits] with n hn
    exact ⟨fun i => 2*i,axialBill n ω K g r,
      tendsto_atTop_mono (f:=id) (fun i => by simp only [id]; omega) tendsto_id,
      axial_limit hb K g r n,hc _ _ _ hn⟩
  have ho := hp.order axial_weight (adjust_price hg hu) hk hg hu hr hw (contact_limit hw.1)
  rw [mul_div_cancel_left₀ _ (by positivity : (4:ℝ)*r ≠ 0)] at ho
  linarith only [ho]


end TorusFee
end FrustratedXXZ
