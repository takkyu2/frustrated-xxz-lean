module

public import J1J2.Bragg
public import XXZ.CuspOrbit

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

open Neel
variable {ω : State} {t K g : ℝ} {x : Cell}

def halfAngle := Real.sqrt (1/2)
def swapX (ω : State) := XY.spin halfAngle halfAngle ω
def swapY (ω : State) := swapX (XY.phase Complex.I ω)

theorem halfAngle_sq : halfAngle^2 = 1/2 := Real.sq_sqrt (by norm_num)
theorem rot_unit : halfAngle^2 + halfAngle^2 = 1 := by rw [halfAngle_sq]; norm_num
theorem rot_cos : Neel.cosine halfAngle halfAngle = 0 := sub_self _
theorem rot_sin : Neel.sine halfAngle halfAngle = 1 := by
  unfold Neel.sine
  linarith only [halfAngle_sq]

theorem swapX_ti (h : TI ω) : TI (swapX ω) := h.spin rot_unit
theorem swapY_ti (h : TI ω) : TI (swapY ω) := swapX_ti (phase_ti h Complex.norm_I)

theorem xx_zero (h : TI ω) : transverseKernel ω 0 = 1/4 := by
  let F : Finset Cell := {0}
  let i : F := ⟨0,by simp [F]⟩
  have he := x_kernel h (inPatch F) i i
  have hs : spinX i * spinX i = ((1/4:ℝ):ℂ) • (1 : Op F) := by
    simp only [spinX,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
      ladder_nilpotent,eq_sub_of_add_eq (anti_commute i)]
    unfold hop
    push_cast
    module
  have hu := readout_one h (inPatch F)
  rw [sub_self,hs,readout,moment_smul,Complex.re_ofReal_mul] at he
  unfold readout at hu
  rw [hu,mul_one] at he
  exact he.symm

theorem xx_off (h : Local ω) (hn : (0:Cell) ≠ x) :
    transverseKernel ω x = ((corr ω 0 x).re + (ω [(0,false),(x,false)]).re)/2 := by
  have he : (ω [(0,false),(x,true)]).re = (corr ω 0 x).re := local_holes_pair h hn
  have ha : ω [(0,true),(x,true)] = conj (ω [(0,false),(x,false)]) :=
    Cusp.adjoint h hn.symm false
  simp only [transverseKernel,ha,Complex.add_re,Complex.conj_re,he,corr]
  ring

theorem xy_off (h : TI ω) (hn : (0:Cell) ≠ x) :
    transverseKernel ω x + transverseKernel (XY.phase Complex.I ω) x = pair ω 0 x := by
  have hy : XY.phase Complex.I ω [(0,false),(x,false)] = -ω [(0,false),(x,false)] := by
    simp [phase,XY.rotate,wordPhase]
  have hz : corr (XY.phase Complex.I ω) 0 x = corr ω 0 x :=
    phase_neutral Complex.norm_I ω _ (by simp [charge])
  rw [xx_off h.1 hn,xx_off (phase_ti h Complex.norm_I).1 hn,hy,hz,Complex.neg_re]
  unfold pair corr
  ring

theorem swapX_zz (h : TI ω) (x : Cell) :
    longitudinalBond (swapX ω) 0 x = 4*transverseKernel ω x := by
  by_cases hn : (0:Cell) = x
  · subst x
    have hh := swapX_ti h
    rw [xx_zero h,longitudinalBond,joint_diag hh]
    unfold rho corr
    ring
  rw [xx_off h.1 hn,swapX,Cusp.quarter h.1 hn rot_unit rot_cos rot_sin]
  ring

theorem swapX_bZ (h : TI ω) : bZ (swapX ω) = bX ω := by
  apply congrArg Gram.weight
  funext x
  have he := swapX_zz h x
  unfold longitudinalBond at he
  unfold zcorr checker checkerCorr xcorr
  rw [stagger_zero,one_mul]
  exact congrArg (stagger x * ·) (by linarith only [he])

theorem swapY_bZ (h : TI ω) : bZ (swapY ω) = bY ω :=
  swapX_bZ (phase_ti h Complex.norm_I)

theorem diag_corr (h : TI ω) (x : Cell) : (corr ω x x).re = (corr ω 0 0).re := diag_pair h x

theorem iso_edge (h : TI ω) (x : Cell) :
    bondMean (-(1/2)) 1 ω x = (Neel.exchange ω 0 x + 1)/4 := by
  rw [bondMean,Neel.exchange,diag_corr h x]
  unfold corr pair
  ring

theorem swapX_energy (h : TI ω) (g : ℝ) :
    physical (1/2) 1 g (swapX ω) = physical (1/2) 1 g ω := by
  have he (x : Cell) (hn : 0 ≠ x) :
      bondMean (-(1/2)) 1 (swapX ω) x = bondMean (-(1/2)) 1 ω x := by
    rw [iso_edge (swapX_ti h),iso_edge h,swapX,exchange_spin rot_unit h.1 hn]
  simp only [physical,fun a => he _ (step_ne a),fun a => he _ (diagonal_ne a).symm]

theorem iso_phase (ω : State) (g : ℝ) :
    physical (1/2) 1 g (XY.phase Complex.I ω) = physical (1/2) 1 g ω := by
  rw [← density_twist,twist_phase,density_phase Complex.norm_I,density_twist]

theorem swapY_energy (h : TI ω) (g : ℝ) :
    physical (1/2) 1 g (swapY ω) = physical (1/2) 1 g ω := by
  rw [swapY,swapX_energy (phase_ti h Complex.norm_I),iso_phase]

theorem Ground.swap_x (h : Ground (1/2) 1 g ω) : Ground (1/2) 1 g (swapX ω) :=
  ⟨swapX_ti h.1,fun _ hv => (swapX_energy h.1 g).le.trans (h.2 _ hv)⟩

theorem Ground.swap_y (h : Ground (1/2) 1 g ω) : Ground (1/2) 1 g (swapY ω) :=
  ⟨swapY_ti h.1,fun _ hv => (swapY_energy h.1 g).le.trans (h.2 _ hv)⟩

theorem ground_zero_z (g : ℝ) : ∃ ω, Ground (1/2) 1 g ω ∧ bZ ω = 0 := by
  obtain ⟨ω,hw,he⟩ := ground_zero_x (1/2) 1 g
  exact ⟨_,hw.swap_x,(swapX_bZ hw.1).trans he⟩

theorem rate_bond (h : TI ω) (x : Cell) :
    bondMean (-0) 1 ω x = longitudinalBond ω 0 x / 4 := by
  rw [bondMean,longitudinalBond,diag_corr h x]
  unfold pair corr
  ring

theorem sum_edge (h : TI ω) (hn : (0:Cell) ≠ x) :
    bondMean (-0) 1 (swapX ω) x + bondMean (-0) 1 (swapY ω) x +
      bondMean (-0) 1 ω x = bondMean (-(1/2)) 1 ω x := by
  rw [rate_bond (swapX_ti h),rate_bond (swapY_ti h),swapY,swapX_zz h,
    swapX_zz (phase_ti h Complex.norm_I),bondMean,bondMean]
  linarith only [xy_off h hn]

theorem sum_rate (h : TI ω) (g : ℝ) :
    zRate g (swapX ω) + zRate g (swapY ω) + zRate g ω = physical (1/2) 1 g ω := by
  have he (d : Bool → Cell) (hn : ∀ a, (0:Cell) ≠ d a) :
      (∑ a, bondMean (-0) 1 (swapX ω) (d a)) + (∑ a, bondMean (-0) 1 (swapY ω) (d a)) +
        (∑ a, bondMean (-0) 1 ω (d a)) = ∑ a, bondMean (-(1/2)) 1 ω (d a) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => sum_edge h (hn a)
  unfold zRate physical
  rw [← he step step_ne,← he diagStep (fun a => (diagonal_ne a).symm)]
  ring

theorem physical_split (t K g : ℝ) (ω : State) :
    physical t K g ω = 2*t*physical (1/2) 1 g ω + (K-2*t)*zRate g ω := by
  simp only [zRate,physical,bondMean,Fintype.sum_bool]
  ring

theorem Ground.compare_axes (h : Ground t K g ω) :
    (K-2*t)*(3*zRate g ω - physical (1/2) 1 g ω) ≤ 0 := by
  have hx := h.2 _ (swapX_ti h.1)
  have hy := h.2 _ (swapY_ti h.1)
  rw [physical_split t,physical_split t K g (swapX ω),swapX_energy h.1] at hx
  rw [physical_split t,physical_split t K g (swapY ω),swapY_energy h.1] at hy
  rw [← sum_rate h.1]
  linarith only [hx,hy]

theorem Ground.plane_rate (h : Ground t K g ω) (hk : K < 2*t) :
    physical (1/2) 1 g ω ≤ 3*zRate g ω :=
  sub_nonneg.mp (nonneg_of_mul_nonpos_right h.compare_axes (sub_neg.mpr hk))

theorem Ground.axis_rate (h : Ground t K g ω) (hk : 2*t < K) :
    3*zRate g ω ≤ physical (1/2) 1 g ω :=
  sub_nonpos.mp (nonpos_of_mul_nonpos_right h.compare_axes (sub_pos.mpr hk))

end FrustratedXXZ
