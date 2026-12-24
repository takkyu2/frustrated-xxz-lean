module

public import J1J2.Triangle

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {L n : ℕ} {t K g r A B : ℝ} {ω : State} {p : Site L}

def cNN (ω : State) := axialMean (fun x => pair ω 0 x / 2) step
def dNN (ω : State) := -axialMean (zPair ω) step
def cDiag (ω : State) := axialMean (fun x => pair ω 0 x / 2) diagStep
def dDiag (ω : State) := axialMean (zPair ω) diagStep

theorem Balanced.near_eq (h : Balanced ω) : near (transverseKernel ω) = cNN ω := by
  rw [near,(h _ (step_ne false)).1,(h _ (step_ne true)).1]
  rfl

theorem Balanced.cnn_cap (hw : TI ω) (h : Balanced ω) : |cNN ω| ≤ 1/4 := by
  rw [← h.near_eq,near,abs_le]
  constructor <;> linarith only [abs_le.mp (x_cap hw (step false)),abs_le.mp (x_cap hw (step true))]

theorem Balanced.diagonal (hw : TI ω) (h : Balanced ω) :
    2*cNN ω-1/4 ≤ cDiag ω := by
  have hz := kernel_even (kernel_pos false hw) (step true)
  change transverseKernel ω (-(step true)) = transverseKernel ω (step true) at hz
  have ha := x_triangle hw (step false) (step true)
  have hb := x_triangle hw (step false) (-(step true))
  rw [hz,← sub_eq_add_neg] at hb
  rw [← h.near_eq,near,cDiag,axialMean,← (h _ (diagonal_ne false).symm).1,
    ← (h _ (diagonal_ne true).symm).1]
  simp only [diagStep,Bool.false_eq_true,ite_true,ite_false]
  linarith only [ha,hb]

theorem z_diagonal (hw : TI ω) : 2*dNN ω-1/4 ≤ dDiag ω := by
  have ha := (z_triangle hw (step false) (step true)).2
  have hb := (z_triangle hw (step false) (-(step true))).2
  rw [z_even hw,← sub_eq_add_neg] at hb
  simp only [dNN,dDiag,axialMean,diagStep,Bool.false_eq_true,ite_true,ite_false]
  linarith only [ha,hb]

theorem z_diag_cap (hw : TI ω) : |dDiag ω| ≤ 1/4 := by
  rw [dDiag,axialMean,abs_le]
  constructor <;> linarith only [abs_le.mp (z_cap hw (diagStep false)),abs_le.mp (z_cap hw (diagStep true))]

theorem corr_density (ω : State) (K g : ℝ) :
    density (1/2) K g ω = -2*(2*cNN ω + K*dNN ω - g*(2*cDiag ω+K*dDiag ω)) := by
  simp only [density,bondMean,Fintype.sum_bool,cNN,dNN,cDiag,dDiag,axialMean,zPair,pair,rho]
  ring

def costScalar (K g c d e f x y : ℝ) :=
  c + K*d + (d+K*c)*x + g*(-e-K*f+(f+K*e)*y)

theorem radial_eq (h : Balanced ω) (K g x y : ℝ) :
    radial ω K g x y = costScalar K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) x y := by
  have hs (a) := (h _ (step_ne a)).2
  have hd (a) := (h _ (diagonal_ne a).symm).2
  simp only [radial,shell,axialMean,costScalar,baseCost,waveCost,cNN,dNN,cDiag,dDiag,hs,hd]
  ring

theorem cluster_ti (h : TI ω) : 2*cNN ω + dNN ω ≤ 1143/3200 := by
  have he := Cluster.local_bound (m:=Cluster.view ω) (h.1 Cluster.Node Cluster.place)
  rw [Cluster.cancel h] at he
  unfold Cluster.T Cluster.D at he
  unfold cNN dNN axialMean zPair
  linarith only [he]

end FrustratedXXZ
