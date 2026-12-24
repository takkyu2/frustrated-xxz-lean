module

public import J1J2.StencilGauge
public import J1J2.StencilBound

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Stencil

open TorusFee TorusFee.Harmonic

variable {r n m w : ℕ} {B t : ℤ}

variable {width : ℕ} {a b : Stacks} {c : Samples} {s : ℝ} {ω : State}


namespace Frame

variable {v : Frame} {q : Trace} {j : Fee} {p : Bank} {K g : ℝ}

def delta (v : Frame) (q : Trace) :=
  minus (scaleBy 10000000000 v.balance) (scaleBy (v.s^2) (q.mask v.w))

def Covers (v : Frame) (q : Trace) := loss v.w (v.delta q) ≤ 3200*v.s^2

instance (v : Frame) (q : Trace) : Decidable (v.Covers q) :=
  inferInstanceAs (Decidable (loss v.w (v.delta q) ≤ 3200*v.s^2))

theorem reduction (hu : v.Covers q) (hs : 0 < v.s) (hd : 4 ≤ v.w) (hω : TI ω) :
    q.readout (Harmonic.mean (transverseKernel ω))/10000000000 - 0.00000001 ≤
      v.contact (transverseKernel ω) := by
  have he := (abs_le.mp (deviation v.w (v.delta q) (f:=transverseKernel ω)
    (kernel_even (kernel_pos false hω)) (x_cap hω))).1
  rw [delta,weigh_sub,weigh_scale,weigh_scale,q.weigh_mask hd] at he
  push_cast at he
  have hh : (loss v.w (v.delta q):ℝ) ≤ 3200*(v.s:ℝ)^2 := by
    unfold Covers at hu
    exact_mod_cast hu
  unfold delta at hh
  have ht : (0:ℝ) < v.s := by exact_mod_cast hs
  rw [contact,le_div_iff₀ (by positivity)]
  linarith only [he,hh]

theorem trace_bound (h : v.Checked p j) (hp : p.Ready)
    (hu : v.Covers q) (hd : 4 ≤ v.w)
    (hk : 0 ≤ K) (hk' : K ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1/3)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) :
    q.readout (Harmonic.mean (transverseKernel ω))/10000000000 - v.weight*bx ω ≤
      j.bill K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) / 4 + 0.000001 := by
  linarith only [h.bound hp hk hk' hg hg' hw hb,reduction hu h.pos hd hw.1]

end Frame

end Stencil
end FrustratedXXZ
