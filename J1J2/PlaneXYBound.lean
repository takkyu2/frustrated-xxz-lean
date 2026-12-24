module

public import J1J2.PlaneXYSheet
public import J1J2.StencilCover

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Stencil

open TorusFee TorusFee.Harmonic


namespace PlaneXY

def target : Trace :=
  ⟨561881840,1359500463,1349510995,953817940,1543038550,913954579,538986024,1381751676,672934743⟩

set_option maxRecDepth 32000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem reduction : basis.Covers target := by decide +kernel

theorem bound {K g : ℝ} {ω : State}
    (hk : 0 ≤ K) (hk' : K ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1/3)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) :
    target.readout (Harmonic.mean (transverseKernel ω))/10000000000 -
      (17110064511885223113/18446744073709551616)*bx ω ≤
      fee.bill K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) / 4 + 0.000001 := by
  rw [← weight]
  exact Frame.trace_bound valid H64.ready reduction (by decide) hk hk' hg hg' hw hb

end PlaneXY

end Stencil
end FrustratedXXZ
