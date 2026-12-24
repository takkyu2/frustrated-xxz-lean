module

public import J1J2.StencilCover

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

/-- The skew packet can have a larger rank than the test in the
infrared estimate. The rank does not enter the pointwise fee. -/
def remove (v : Frame) (c : Samples) : Frame := {v with ab := v.balance, ee := c}

def spare (v : Frame) (r : ℕ) (a : Stacks) (f : Cell → ℝ) :=
  Harmonic.shell (loc v.w) (taps v.w r v.s a) (taps v.w r v.s a) f

theorem trace_with_spare (h : v.Checked p j) (hp : p.Ready)
    (hm : Matches v.w r width t a a c)
    (hu : (v.remove c).Covers q) (hd : 4 ≤ v.w)
    (hk : 0 ≤ K) (hk' : K ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1/3)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) :
    q.readout (Harmonic.mean (transverseKernel ω))/10000000000 +
    v.spare r a (transverseKernel ω) - v.weight*bx ω ≤
      j.bill K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) / 4 + 0.000001 := by
  have hx := reduction hu h.pos hd hw.1
  have he (f : Cell → ℝ) : (v.remove c).contact f = v.contact f - v.spare r a f := by
    rw [contact,spare,hm.shell,contact]
    change weigh v.w (minus v.balance c) (Harmonic.mean f)/(v.s:ℝ)^2 = _
    rw [weigh_sub,sub_div]
  rw [he] at hx
  linarith only [h.bound hp hk hk' hg hg' hw hb,hx]

end Frame


end Stencil
end FrustratedXXZ
