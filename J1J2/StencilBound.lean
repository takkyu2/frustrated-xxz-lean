module

public import J1J2.StencilFee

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

open Token

variable {K g x y z a₀ b₀ c₀ d₀ e₀ f₀ : ℝ} {u : ℤ} {p : Bank}


structure Frame where
  w : ℕ
  r : ℕ
  width : ℕ
  t : ℤ
  s : ℤ
  a : Stacks
  b : Stacks
  e : Stacks
  z : Stacks
  aa : Samples
  bb : Samples
  bz : Samples
  zz : Samples
  ab : Samples
  ee : Samples

namespace Frame

variable (v : Frame) (p : Bank) (j : Fee)

structure Checked : Prop where
  pos : 0 < v.s
  mu : 0 ≤ total v.w v.ab
  depth : 2*(v.w+2) ≤ p.N
  aa : Matches v.w v.r v.width v.t v.a v.a v.aa
  bb : Matches v.w v.r v.width v.t v.b v.b v.bb
  bz : Matches v.w v.r v.width v.t v.b v.z v.bz
  zz : Matches v.w v.r v.width v.t v.z v.z v.zz
  ab : Matches v.w v.r v.width v.t v.a v.b v.ab
  ee : Matches v.w v.r v.width v.t v.e v.e v.ee
  X : Fits p v.s (Token.main p v.w v.aa) j.X
  Y : Fits p v.s (side p v.w v.aa) j.Y
  Z : Fits p v.s (far p v.w v.aa) j.Z
  P : Fits p v.s (Token.main p v.w v.bb) j.P
  B : Fits p v.s (mixed p v.w v.bz v.zz) j.B
  H : Fits p v.s (extra p v.w v.zz) j.H

def balance := minus v.ab v.ee

def contact (v : Frame) (f : Cell → ℝ) :=
  weigh v.w v.balance (Harmonic.mean f)/(v.s:ℝ)^2

def weight (v : Frame) := (total v.w v.ab:ℝ)/(v.s:ℝ)^2

variable {v p j}

theorem Checked.bound (h : v.Checked p j) (hp : p.Ready)
    (hk : 0 ≤ K) (hk' : K ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1/3)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) :
    4*(v.contact (transverseKernel ω)-v.weight*bx ω) ≤
      j.bill K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) + 0.000002 := by
  have ha : 0 ≤ mass (taps v.w v.r v.s v.a) (taps v.w v.r v.s v.b) := by
    rw [h.ab.mass]
    exact div_nonneg (by exact_mod_cast h.mu) (sq_nonneg _)
  have h0 := panel_fee (loc v.w) _ _ (taps v.w v.r v.s v.z)
    (account _ _ _ _) ha hk hg (by linarith only [hg']) hw hb
  rw [h.ab.shell,h.ab.mass,h.aa.charge,h.aa.charge,h.aa.charge,h.bb.charge,h.bz.charge,
    h.zz.charge,h.zz.charge,← mul_div_assoc,← sub_div] at h0
  have hd : |dNN ω| ≤ 1/4 := by
    rw [dNN,abs_neg,axialMean,abs_le]
    constructor <;> linarith only [abs_le.mp (z_cap hw.1 (step false)),
      abs_le.mp (z_cap hw.1 (step true))]
  have he : |cDiag ω| ≤ 1/4 := by
    rw [cDiag,axialMean,← (hb _ (diagonal_ne false).symm).1,
      ← (hb _ (diagonal_ne true).symm).1,abs_le]
    constructor <;> linarith only [abs_le.mp (x_cap hw.1 (diagStep false)),
      abs_le.mp (x_cap hw.1 (diagStep true))]
  have h1 := Fee.price (j:=j) (Token.Fits.close h.X hp h.pos (main_eq hp h.depth _))
    (Token.Fits.close h.Y hp h.pos (side_eq hp h.depth _))
    (Token.Fits.close h.Z hp h.pos (far_eq hp h.depth _))
    (Token.Fits.close h.P hp h.pos (main_eq hp h.depth _))
    (Token.Fits.close h.B hp h.pos (mixed_eq hp h.depth _ _))
    (Token.Fits.close h.H hp h.pos (extra_eq hp h.depth _))
    hk hk' hg hg' (hb.cnn_cap hw.1) hd he (z_diag_cap hw.1)
  refine le_trans ?_ (h0.trans h1)
  rw [contact,balance,weigh_sub,sub_div,weight]
  linarith only [div_nonneg (h.ee.positive hw.1) (sq_nonneg (v.s:ℝ))]

end Frame

end Stencil
end FrustratedXXZ
