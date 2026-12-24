module

public import J1J2.TurnRows

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Turn

open Cluster Diag

variable {m : Table Node} {ω : State} {σ : Config Node} {e : Cluster.Bond}
  {v : ℕ → ℕ} {u : Tariff}

def Tariff.ax (u : Tariff) : ℝ := 2*(u.a0:ℝ)+4*(u.a1:ℝ)+2*(u.a2:ℝ)
def Tariff.dg (u : Tariff) : ℝ := (u.b0:ℝ)+4*(u.b1:ℝ)-2*(u.b2:ℝ)
def Tariff.hop (u : Tariff) : ℝ := 2*(u.h0:ℝ)+4*(u.h1:ℝ)

theorem score_eq (h : TI ω) (u : Tariff) :
    score u (view ω) =
      u.hop * (Cluster.T ω (step false)+Cluster.T ω (step true)) +
      (u.hD:ℝ) * (Cluster.T ω (diagStep false)+Cluster.T ω (diagStep true)) +
      u.ax * (Cluster.D ω (step false)+Cluster.D ω (step true)) +
      u.dg * (Cluster.D ω (diagStep false)+Cluster.D ω (diagStep true)) := by
  simp only [score,transfer_eq h,signs_eq h,near0_eq,near1_eq,near2_eq,diag0_eq,diag1_eq,
    diag2_eq,wide1_eq,wide2_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  change _ = u.hop * (Cluster.T ω (1,0)+Cluster.T ω (0,1)) +
    (u.hD:ℝ) * (Cluster.T ω (1,1)+Cluster.T ω (1,-1)) +
    u.ax * (Cluster.D ω (1,0)+Cluster.D ω (0,1)) +
    u.dg * (Cluster.D ω (1,1)+Cluster.D ω (1,-1))
  unfold Tariff.ax Tariff.dg Tariff.hop
  ring

theorem Verified.cost (h : Verified u v) (hw : TI ω) (hb : Balanced ω) :
    4*(u.ax+u.hop)*cNN ω + 4*u.hop*dNN ω +
    4*((u.hD:ℝ)-u.dg)*cDiag ω + 4*(u.hD:ℝ)*dDiag ω ≤ (u.cap:ℝ)-u.ax-u.dg := by
  have he := h.bound (m:=view (rotate ω)) ((ti hw).1 Node place)
  rw [score_eq (ti hw),T_axial hw hb,T_diagonal hw hb,D_axial hw hb,D_diagonal hw hb] at he
  linarith only [he]

end Turn
end FrustratedXXZ
