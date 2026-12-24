module

public import J1J2.SeamCache
public import J1J2.DoublePressure

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

open XY.Square XY.Square.Neel

open Trial.Double

open Letter

open Lane


open Digits

def cost (z : Terms) (K g : ℝ) := z.atPoint K g / 10^9

def Quote (z u : Terms) (C E : ℕ) : Prop :=
  let v := 1-(shrink E)^12
  let D := 32*(C:ℝ)
  (z.a:ℝ)/10^9 ≤ u.a/D-v/2 ∧ (z.b:ℝ)/10^9 ≤ u.b/D-v/4 ∧
  u.c/D+v/2 ≤ (z.c:ℝ)/10^9 ∧ u.d/D+v/4 ≤ (z.d:ℝ)/10^9

theorem Quote.point {z u : Terms} {C E : ℕ} (h : Quote z u C E)
    {K g : ℝ} (hk : 0 ≤ K) (hg : 0 ≤ g) :
    cost z K g ≤ u.atPoint K g / (32*(C:ℝ)) -
      (1+g)*(2+K)*(1-(shrink E ^ 2 * (1-1/(E:ℝ)))^4)/4 := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have he : (shrink E ^ 2 * (1-1/(E:ℝ)))^4 = shrink E ^ 12 := by unfold shrink; ring
  rw [he,cost,Terms.atPoint,Terms.atPoint]
  linear_combination ha + K*hb + g*hc + (g*K)*hd

variable {n E R : ℕ} {d : Digits n} {c : Cache} {p : Ratio}
  {z u : Terms} {K g : ℝ} {ω : State}

theorem estimate (h : d.Good) (hl : d.limits E R) (hv : d.Verified c) (hp : Circle p)
    (hu : result p (d.sample c E) = u) (hz : Quote z u (common p (d.measure E)) E)
    (hw : Minimizer (1/2) K g ω) (hk : 0 ≤ K) (hg : 0 ≤ g) :
    cost z K g ≤ 2*cNN ω + K*dNN ω - g*(2*cDiag ω + K*dDiag ω) := by
  have he : 0 < E := by
    simp only [limits,Bool.and_eq_true,decide_eq_true_eq] at hl
    exact hl.1.1.1
  obtain ⟨r,hr⟩ := hp.rotor
  have hh := h.repair hl
  have hs := result_eq (kept_rep hh) (hv.observed h he) hr K g
  have hf : (0:ℝ) < common p (d.measure E) := by
    have h₁ := h.pos
    have h₂ := hr.pos
    unfold common Digits.measure
    positivity
  rw [hu] at hs
  apply (hz.point hk hg).trans
  apply le_trans _ (checked hh hw hk hg (stitch_unit r))
  rw [tested,hs]
  apply le_of_eq
  congr 1
  field_simp

end Seam

end FrustratedXXZ
