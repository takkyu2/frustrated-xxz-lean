module

public import J1J2.Exchange
public import J1J2.Torus
public import J1J2.TorusCost

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace FiniteSweep

open Neel TorusWindow

variable {X : Type} [Fintype X] {L : ℕ} {ψ φ : Wave (Site L)}
    {t K g a b : ℝ} {U : Op (Site L)} {i j : Site L}

theorem four (x y : X) (hn : x ≠ y) :
    (4:ℂ) • edgeH (-(1/2)) 1 x y = Neel.interaction x y := by
  rw [interaction_eq,ladder_commute hn false true,edgeH_eq]
  simp only [spinZ,hop,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,neg_neg,one_smul,show (4:ℕ) = 2+2 by decide,add_smul,two_smul,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  module

theorem dot (hn : i ≠ j) (ψ : Wave (Site L)) :
    (ev ψ (Neel.interaction i j)).re = 4 * Mirror.bare (-(1/2)) 1 ψ i j := by
  rw [← four i j hn,ev_smul,← edgeH_ev]
  norm_num

theorem rigid (h : Rotation a b U) (hn : i ≠ j) :
    Mirror.bare (-(1/2)) 1 (U *ᵥ ψ) i j = Mirror.bare (-(1/2)) 1 ψ i j := by
  apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
  rw [← dot hn,← dot hn,ev_post]
  exact congrArg (fun M => (ev ψ M).re) (h.interaction i j)

theorem move (h : Rotation a b U) (hw : TorusGround (1/2) 1 g ψ) :
    TorusGround (1/2) 1 g (U *ᵥ ψ) := by
  have hm : mass (U *ᵥ ψ) = mass ψ := by
    apply Complex.ofReal_injective
    rw [← ev_square,h.gate,ev_one]
  refine ⟨hm.trans hw.1,fun φ hφ => ?_⟩
  have hr : torusEnergy (1/2) 1 g (U *ᵥ ψ) = torusEnergy (1/2) 1 g ψ := by
    simp only [torusEnergy,exchange_eq,rigid h (neighbor_ne L _ _),rigid h (diag_distinct _ _)]
  exact hr.le.trans (hw.2 φ hφ)

theorem fixed_x (he : Even (L+3)) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : TorusGround (1/2) 1 g ψ) (i j : Site L) :
    ev ψ (vertical i * vertical j) = ev ψ (horizontal i * horizontal j) := by
  obtain ⟨U,h⟩ := Neel.rotation (Site L) rot_unit
  obtain ⟨c,hc,ht⟩ := (move h hw).unique hw he (by norm_num) (by norm_num) hg hu
  have hh : ev (U *ᵥ ψ) (vertical i * vertical j) =
      ev ψ (act U (vertical i * vertical j)) := ev_post ..
  rw [ht,ev_scale,hc,one_pow,one_smul,h.gate.act_mul,h.z,h.z,rot_cos,rot_sin] at hh
  simpa only [Complex.ofReal_zero,Complex.ofReal_one,zero_smul,one_smul,add_zero] using hh

end FiniteSweep
end FrustratedXXZ
