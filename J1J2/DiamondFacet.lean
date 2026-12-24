module

public import J1J2.DiamondSum
public import J1J2.StencilCover

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Diamond

open Sector Stencil TorusFee

variable {ω : State} {K g c d e f Q x : ℝ}


/-- The same six distant coefficients are used at both ends of a strip.
Only four short-distance coefficients need to change with the coupling. -/
structure Facet where
  x : ℤ
  z : ℤ
  y : ℤ
  v : ℤ
  cap : ℤ

def tail (q : Stencil.Trace) (v : Cell → ℝ) :=
  ((q.third:ℝ)*average v 2 + (q.fourth:ℝ)*average v 3 +
   (q.fifth:ℝ)*average v 4 + (q.sixth:ℝ)*average v 5 +
   (q.seventh:ℝ)*average v 6 + (q.eighth:ℝ)*average v 7) / 10000000000

def short (q : Stencil.Trace) (c e : ℝ) :=
  ((q.zero:ℝ)/4 + (q.first:ℝ)*c + (q.second:ℝ)*e)/10000000000

namespace Facet

def active (t : Facet) (c d e f Q : ℝ) :=
  ((t.x:ℝ)*c-(t.z:ℝ)*d+(t.y:ℝ)*e+(t.v:ℝ)*f-(t.cap:ℝ))/10000000000 ≤ Q

def unit : ℤ := 17592186044416

def times (n : ℤ) := unit*n

structure Checks (t : Facet) (q : Stencil.Trace)
    (l : List (Link 13)) (s : Fold.Prices) : Prop where
  top : s.cap + (s.err:ℤ)*2^13 = 4*times t.cap
  c0 : sumAt Link.t l 0 = times t.x
  d0 : sumAt Link.z l 0 = times t.z
  e0 : sumAt Link.t l 1 = times t.y
  f0 : sumAt Link.z l 1 = times t.v
  x2 : sumAt Link.t l 2 = -times q.third
  z2 : sumAt Link.z l 2 = 0
  x3 : sumAt Link.t l 3 = -times q.fourth
  z3 : sumAt Link.z l 3 = 0
  x4 : sumAt Link.t l 4 = -times q.fifth
  z4 : sumAt Link.z l 4 = 0
  x5 : sumAt Link.t l 5 = -times q.sixth
  z5 : sumAt Link.z l 5 = 0
  x6 : sumAt Link.t l 6 = -times q.seventh
  z6 : sumAt Link.z l 6 = 0
  x7 : sumAt Link.t l 7 = -times q.eighth
  z7 : sumAt Link.z l 7 = 0

end Facet

theorem singles {v : Cell → ℝ} (h : ∀ i, v (-i) = v i) :
    average v 0 = axialMean v step ∧ average v 1 = axialMean v diagStep := by
  have h1 := h (1,0)
  have h2 := h (0,1)
  have h3 := h (1,1)
  have h4 := h (1,-1)
  have hn (i j : ℤ) : -((i,j):Cell) = (-i,-j) := rfl
  norm_num [average,Crown.orbit,ray,axialMean,diagStep,step,Prod.mk_sub_mk,Prod.mk_add_mk,
    hn] at h1 h2 h3 h4 ⊢
  constructor <;> linarith only [h1,h2,h3,h4]

theorem near_averages (h : TI ω) (hb : Balanced ω) :
    average (transverseKernel ω) 0 = cNN ω ∧ average (transverseKernel ω) 1 = cDiag ω ∧
    average (zPair ω) 0 = -dNN ω ∧ average (zPair ω) 1 = dDiag ω := by
  have ht := singles (v:=transverseKernel ω) (kernel_even (kernel_pos false h))
  have hz := singles (z_even h)
  rw [ht.1,ht.2,hz.1,hz.2,dNN,neg_neg,dDiag,← hb.near_eq,
    cDiag,axialMean,axialMean,axialMean,← (hb _ (diagonal_ne false).symm).1,
    ← (hb _ (diagonal_ne true).symm).1]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem trace_eq (q : Stencil.Trace) (hw : TI ω) (hb : Balanced ω) :
    q.readout (Harmonic.mean (transverseKernel ω))/10000000000 =
      short q (cNN ω) (cDiag ω) + tail q (transverseKernel ω) := by
  have h0 := near_averages hw hb
  have he := center (f:=transverseKernel ω) (kernel_even (kernel_pos false hw))
  have hz : Harmonic.mean (transverseKernel ω) (0,0) = 1/4 := by
    norm_num [Harmonic.mean,show ((0,0):Cell) = 0 by rfl,xx_zero hw]
  rw [← h0.1,← h0.2.1,short,tail]
  simp only [he,Stencil.Trace.readout]
  norm_num [ray,hz]
  ring

theorem Facet.Checks.control {t : Facet} {q : Stencil.Trace} {l : List (Link 13)}
    {s : Fold.Prices} (h : t.Checks q l s) (hv : Accepted l s) (hw : TI ω) (hb : Balanced ω) :
    t.active (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) (tail q (transverseKernel ω)) := by
  have ha := averaged hv hw hb
  have ht : (s.cap:ℝ)+(s.err:ℝ)*2^13 = 4*(Facet.times t.cap:ℝ) := by exact_mod_cast h.top
  have hk := near_averages hw hb
  rw [ht,test,simplify] at ha
  simp only [h.c0,h.d0,h.e0,h.f0,h.x2,h.z2,h.x3,h.z3,h.x4,h.z4,h.x5,h.z5,h.x6,h.z6,
    h.x7,h.z7,hk.1,hk.2.1,hk.2.2.1,hk.2.2.2,Facet.times,Facet.unit] at ha
  push_cast at ha
  unfold Facet.active tail
  linarith only [ha]

theorem limits (h : TI ω) (hb : Balanced ω) :
    |cNN ω| ≤ 1/4 ∧ |dNN ω| ≤ 1/4 ∧ |cDiag ω| ≤ 1/4 ∧ |dDiag ω| ≤ 1/4 := by
  refine ⟨hb.cnn_cap h,?_,?_,z_diag_cap h⟩
  · rw [dNN,abs_neg,axialMean,abs_le]
    constructor <;> linarith only [abs_le.mp (z_cap h (step false)),
      abs_le.mp (z_cap h (step true))]
  rw [cDiag,axialMean,← (hb _ (diagonal_ne false).symm).1,
    ← (hb _ (diagonal_ne true).symm).1,abs_le]
  constructor <;> linarith only [abs_le.mp (x_cap h (diagStep false)),
    abs_le.mp (x_cap h (diagStep true))]

end Diamond
end FrustratedXXZ
