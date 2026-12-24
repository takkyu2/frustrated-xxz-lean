module

public import J1J2.DiamondFacet

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Diamond

open Sector Stencil TorusFee

variable {ω : State} {K g c d e f Q x : ℝ}


/-- Affine lower bound on the negated energy density obtained from a single variational trial state. -/
structure Trial where
  a : ℝ
  b : ℝ
  h : ℝ
  j : ℝ

def Trial.excess (p : Trial) (K g c d e f : ℝ) :=
  2*c+K*d-g*(2*e+K*f) - (p.a+K*p.b-g*(p.h+K*p.j))

structure Window where
  q : Stencil.Trace
  fee : Fee
  μ : ℝ
  β : ℝ
  p : Trial
  m : ℝ

def scalar (P B H g : ℝ) := (P-g*B-g^2*H)/(1-2*g)

variable {P B H l u : ℝ}

set_option maxHeartbeats 1400000 in
theorem scalar_chord (h : 0 ≤ 4*P-2*B-H) (hl : l ≤ g) (hu : g ≤ u) (hs : u < 1/2) :
    (u-l)*scalar P B H g ≤ (u-g)*scalar P B H l + (g-l)*scalar P B H u := by
  have ha : 0 < 1-2*l := by linarith only [hl,hu,hs]
  have hb : 0 < 1-2*g := by linarith only [hu,hs]
  have hc : 0 < 1-2*u := by linarith only [hs]
  have h1 : scalar P B H l * (1-2*l) = P-l*B-l^2*H := div_mul_cancel₀ _ ha.ne'
  have h2 : scalar P B H g * (1-2*g) = P-g*B-g^2*H := div_mul_cancel₀ _ hb.ne'
  have h3 : scalar P B H u * (1-2*u) = P-u*B-u^2*H := div_mul_cancel₀ _ hc.ne'
  have h4 : 0 ≤ (u-l)*(u-g)*(g-l)*(4*P-2*B-H) := mul_nonneg (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr (hl.trans hu)) (sub_nonneg.mpr hu)) (sub_nonneg.mpr hl)) h
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos ha hb) hc)
  linarith only [h4,congrArg (fun t => t*(u-g)*(1-2*g)*(1-2*u)) h1,
    congrArg (fun t => t*(u-l)*(1-2*l)*(1-2*u)) h2,
    congrArg (fun t => t*(g-l)*(1-2*l)*(1-2*g)) h3]

namespace Window

variable (v : Window)

def margin (K g c d e f Q : ℝ) :=
  short v.q c e + Q - v.μ*v.β - 0.000001 -
    v.fee.bill K g c d e f / 4 - v.m*v.p.excess K g c d e f

def convex := (0:ℤ) ≤ 4*v.fee.P-2*v.fee.B-v.fee.H

instance : Decidable v.convex :=
  inferInstanceAs (Decidable ((0:ℤ) ≤ 4*v.fee.P-2*v.fee.B-v.fee.H))

variable {v}

set_option maxHeartbeats 2200000 in
theorem join (hc : v.convex) (hl : l ≤ g) (hu : g ≤ u) (hs : u < 1/2)
    (ha : 0 ≤ v.margin K l c d e f Q) (hb : 0 ≤ v.margin K u c d e f Q) :
    0 ≤ v.margin K g c d e f Q := by
  rcases (hl.trans hu).eq_or_lt with he|he
  · rwa [show g=l by linarith only [hl,hu,he]]
  have hz : (0:ℝ) ≤ 4*(v.fee.P/100000000)-2*(v.fee.B/100000000)-(v.fee.H/100000000) := by
    have ht : (0:ℝ) ≤ 4*v.fee.P-2*v.fee.B-v.fee.H := by unfold convex at hc; exact_mod_cast hc
    linarith only [ht]
  have h := scalar_chord hz hl hu hs
  have h1 := mul_nonneg (sub_nonneg.mpr hu) ha
  have h2 := mul_nonneg (sub_nonneg.mpr hl) hb
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr he)
  unfold scalar at h
  unfold margin Fee.bill paid Trial.excess at *
  linarith only [h,h1,h2]

set_option maxHeartbeats 2200000 in
theorem sweep (hl : l ≤ K) (hu : K ≤ u)
    (ha : 0 ≤ v.margin l g c d e f Q) (hb : 0 ≤ v.margin u g c d e f Q) :
    0 ≤ v.margin K g c d e f Q := by
  rcases (hl.trans hu).eq_or_lt with he|he
  · rwa [show K=l by linarith only [hl,hu,he]]
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hu) ha) (mul_nonneg (sub_nonneg.mpr hl) hb)
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr he)
  unfold margin Fee.bill paid Trial.excess at *
  linarith only [h]

end Window

end Diamond
end FrustratedXXZ
