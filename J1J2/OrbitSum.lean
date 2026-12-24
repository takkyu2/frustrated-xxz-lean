module

public import J1J2.Align

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

open Neel
variable {ω u v : State} {g K t D a b : ℝ}

def totalBragg (ω : State) := bX ω+bY ω+bZ ω

def totalPair (ω : State) (x : Cell) := xcorr ω x+ycorr ω x+zcorr ω x

theorem bX_pos (h : TI ω) : 0 ≤ bX ω := by
  rw [← x_twist]
  exact atom_nonneg _ (twist_ti h)

theorem bY_pos (h : TI ω) : 0 ≤ bY ω := bX_pos (phase_ti h Complex.norm_I)

theorem bZ_pos (h : TI ω) : 0 ≤ bZ ω := atom_nonneg true h

theorem total_limit (h : TI ω) :
    Tendsto (fun L => sample L (totalPair ω)) atTop (𝓝 (totalBragg ω)) := by
  have hx {ξ : State} (hv : TI ξ) :
      Tendsto (fun L => sample L (xcorr ξ)) atTop (𝓝 (bX ξ)) := by
    rw [← kernel_x,← x_twist]
    exact (kernel_pos false (twist_ti hv)).limit (kernel_le false (twist_ti hv))
  have hz : Tendsto (fun L => sample L (zcorr ω)) atTop (𝓝 (bZ ω)) :=
    (kernel_pos true h).limit (kernel_le true h)
  rw [show totalPair ω = (fun x => xcorr ω x+ycorr ω x+zcorr ω x) from rfl]
  simp only [sample_add]
  exact ((hx h).add (hx (phase_ti h Complex.norm_I))).add hz

theorem total_bond (h : TI ω) (x : Cell) (hn : 0 ≠ x) :
    totalPair ω x = stagger x*bondMean (-(1/2)) 1 ω x := by
  unfold totalPair ycorr xcorr zcorr checker checkerCorr
  rw [stagger_zero,one_mul,diag_corr h x,← mul_add,← mul_add,xy_off h hn]
  unfold bondMean pair corr
  ring

theorem total_zero (h : TI ω) : totalPair ω 0 = 3/4 := by
  simp only [totalPair,xcorr,ycorr,zcorr,checker,checkerCorr,stagger_zero,xx_zero h,
    xx_zero (phase_ti h Complex.norm_I),joint_diag h]
  unfold rho corr
  ring

theorem total_swap (h : TI ω) : totalBragg (swapY ω) = totalBragg ω := by
  have hh : totalPair (swapY ω) = totalPair ω := by
    funext x
    by_cases hn : 0 = x
    · subst x
      rw [total_zero h,total_zero (swapY_ti h)]
    have h₁ := phase_ti h Complex.norm_I
    rw [total_bond (swapY_ti h) x hn,total_bond h x hn,iso_edge (swapY_ti h),
      swapY,swapX,exchange_spin rot_unit h₁.1 hn,← iso_edge h₁]
    have he (x y) : XY.phase Complex.I ω [(x,true),(y,false)] = ω [(x,true),(y,false)] :=
      phase_neutral Complex.norm_I _ _ (by simp [charge])
    have hi (x y) : XY.phase Complex.I ω [(x,true),(x,false),(y,true),(y,false)] =
        ω [(x,true),(x,false),(y,true),(y,false)] := phase_neutral Complex.norm_I _ _ (by simp [charge])
    simp only [bondMean,pair,joint,he,hi]
  have hf := total_limit (swapY_ti h)
  rw [hh] at hf
  exact tendsto_nhds_unique hf (total_limit h)

theorem two_axes (hg : 0 ≤ g) (hu : g < 1/2) :
    ∃ u v, Ground (1/2) 1 g u ∧ Ground (1/2) 1 g v ∧
      bZ u = 0 ∧ bX u = 0 ∧ bX v = 0 ∧ bY v = 0 ∧ bZ v = bY u := by
  obtain ⟨u,h,hx,hz⟩ := aligned hg hu
  have he := total_swap h.1
  have hs := swapY_bZ h.1
  unfold totalBragg at he
  refine ⟨u,swapY u,h,h.swap_y,hz,hx,?_,?_,hs⟩
  all_goals linarith only [he,hx,hz,hs,bX_pos h.swap_y.1,bY_pos h.swap_y.1]

end FrustratedXXZ
