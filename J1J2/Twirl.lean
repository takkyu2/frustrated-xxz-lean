module

public import J1J2.SymmetricBand

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {L n : ℕ} {t K g r A B : ℝ} {ω : State} {p : Site L}

/-- Two quarter-turn-related states have an isotropic horizontal covariance
after averaging. This operation is performed after the infinite-volume limit. -/
def twirl (ω : State) := (1/2:ℝ) • ω + (1/2:ℝ) • XY.phase Complex.I ω

theorem twirl_ti (h : TI ω) : TI (twirl ω) :=
  stationary_convex plane h.stationary (phase_ti h Complex.norm_I).stationary
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

theorem Minimizer.twirl (h : Minimizer t K g ω) :
    Minimizer t K g (FrustratedXXZ.twirl ω) := by
  refine ⟨twirl_ti h.1,fun v hv => ?_⟩
  have he : density t K g (FrustratedXXZ.twirl ω) =
      (density t K g ω + density t K g (XY.phase Complex.I ω))/2 := by
    simp only [FrustratedXXZ.twirl,density,bondMean,pair,joint,Pi.add_apply,Pi.smul_apply,
      Complex.add_re,Complex.smul_re,smul_eq_mul,Fintype.sum_bool]
    ring
  rw [he,density_phase Complex.norm_I]
  linarith only [h.2 v hv]

theorem twirl_x (ω : State) (x : Cell) :
    transverseKernel (twirl ω) x = (transverseKernel ω x + yPair ω x)/2 := by
  simp only [twirl,transverseKernel,yPair,Pi.add_apply,Pi.smul_apply,Complex.add_re,
    Complex.smul_re,smul_eq_mul]
  ring

theorem twirl_pair (ω : State) (x : Cell) : pair (twirl ω) 0 x = pair ω 0 x := by
  have h : XY.phase Complex.I ω [(0,true),(x,false)] = ω [(0,true),(x,false)] :=
    phase_neutral Complex.norm_I ω _ (by simp [XY.charge])
  simp only [twirl,pair,Pi.add_apply,Pi.smul_apply,h,Complex.add_re,Complex.smul_re,smul_eq_mul]
  ring

def Balanced (ω : State) := ∀ x : Cell, 0 ≠ x →
    transverseKernel ω x = pair ω 0 x / 2 ∧ yPair ω x = pair ω 0 x / 2

theorem twirl_balanced (h : TI ω) : Balanced (twirl ω) := by
  intro x hn
  have hx : transverseKernel (twirl ω) x = pair (twirl ω) 0 x / 2 := by
    rw [twirl_x,twirl_pair,yPair,xy_off h hn]
  have hy : transverseKernel (twirl ω) x + yPair (twirl ω) x = pair (twirl ω) 0 x :=
    xy_off (twirl_ti h) hn
  exact ⟨hx,by linarith only [hy,hx]⟩

theorem twirl_atom (h : TI ω) : bx (twirl ω) = (bx ω + bySpin ω)/2 := by
  refine tendsto_nhds_unique (moment_limit false (twirl_ti h))
    ((((moment_limit false h).add (moment_limit false (phase_ti h Complex.norm_I))).div_const 2).congr
      (fun L => ?_))
  simp only [boxMoment,Gram.square,Gram.cross,kernel,Bool.false_eq_true,ite_false,twirl_x,yPair,
    ← sum_div,sum_add_distrib]
  ring

theorem twirl_physical (h : Ground t K g ω) :
    ∃ ξ, Minimizer t K g ξ ∧ Balanced ξ ∧ 2*bx ξ = bX ω + bY ω := by
  refine ⟨_,h.twist_min.twirl,twirl_balanced h.twist_min.1,?_⟩
  rw [twirl_atom h.twist_min.1,x_twist,y_twist]
  ring

end FrustratedXXZ
