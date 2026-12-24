module

public import J1J2.Correlations

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Turn

open Cluster Neel
variable {ω : State} {x : Cell}

/-- Gauge the quarter turn on both sides. Axial hoppings now give c+d,
while diagonal hoppings give e+f. The operation preserves translations. -/
def rotate (ω : State) := twist (swapX (twist ω))

theorem ti (h : TI ω) : TI (rotate ω) := twist_ti (swapX_ti (twist_ti h))

theorem twist_z (ω : State) (x : Cell) : zPair (twist ω) x = zPair ω x := by
  simp only [zPair,twist_joint,show rho (twist ω) = rho ω from twist_diag ω 0]

theorem twist_x (ω : State) (x : Cell) :
    transverseKernel (twist ω) x = stagger x*transverseKernel ω x := by
  simp only [transverseKernel,twist_pair,stagger_zero,Complex.ofReal_one,one_mul,
    Complex.add_re,Complex.re_ofReal_mul]
  ring

theorem swap_pair (h : TI ω) (hn : 0 ≠ x) :
    pair (swapX ω) 0 x + transverseKernel ω x = pair ω 0 x + zPair ω x := by
  rw [← swap_z h]
  have he : bondMean (-(1/2)) 1 (swapX ω) x = bondMean (-(1/2)) 1 ω x := by
    rw [iso_edge (swapX_ti h),iso_edge h,swapX,exchange_spin rot_unit h.1 hn]
  unfold bondMean pair at he
  unfold pair zPair rho
  linarith only [he]

theorem longitudinal (h : TI ω) (hb : Balanced ω) (hn : 0 ≠ x) :
    zPair (rotate ω) x = stagger x*(pair ω 0 x/2) := by
  rw [rotate,twist_z,swap_z (twist_ti h),twist_x,(hb _ hn).1]

theorem transverse (h : TI ω) (hb : Balanced ω) (hn : 0 ≠ x) :
    pair (rotate ω) 0 x = pair ω 0 x/2 + stagger x*zPair ω x := by
  have he := swap_pair (twist_ti h) hn
  rw [twist_x,(hb _ hn).1,twist_hop,stagger_zero,twist_z] at he
  rw [rotate,twist_hop,stagger_zero,one_mul]
  linear_combination stagger x * he + (pair ω 0 x / 2) * stagger_unit x

theorem T_axial (h : TI ω) (hb : Balanced ω) :
    Cluster.T (rotate ω) (step false)+Cluster.T (rotate ω) (step true) =
      4*(cNN ω+dNN ω) := by
  simp only [Cluster.T,fun a => transverse h hb (step_ne a),stagger_step,
    cNN,dNN,axialMean]
  ring

theorem T_diagonal (h : TI ω) (hb : Balanced ω) :
    Cluster.T (rotate ω) (diagStep false)+Cluster.T (rotate ω) (diagStep true) =
      4*(cDiag ω+dDiag ω) := by
  simp only [Cluster.T,fun a => transverse h hb (diagonal_ne a).symm,stagger_diagStep,
    cDiag,dDiag,axialMean]
  ring

theorem D_axial (h : TI ω) (hb : Balanced ω) :
    Cluster.D (rotate ω) (step false)+Cluster.D (rotate ω) (step true) = 1+4*cNN ω := by
  have he (a) := longitudinal h hb (step_ne a)
  simp only [stagger_step,zPair] at he
  unfold Cluster.D cNN axialMean
  linarith only [he false,he true]

theorem D_diagonal (h : TI ω) (hb : Balanced ω) :
    Cluster.D (rotate ω) (diagStep false)+Cluster.D (rotate ω) (diagStep true) = 1-4*cDiag ω := by
  have he (a) := longitudinal h hb (diagonal_ne a).symm
  simp only [stagger_diagStep,zPair] at he
  unfold Cluster.D cDiag axialMean
  linarith only [he false,he true]

end Turn
end FrustratedXXZ
