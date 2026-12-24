module

public import J1J2.BoxRotation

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

theorem vanish (he : Even (L+3)) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : TorusGround (1/2) 1 g ψ) (i j : Site L) (e : Bool) :
    ev ψ (ladder i e * ladder j e) = 0 := by
  have hh := phase_identical ((hw.turn Complex.norm_I).unique hw he
    (by norm_num) (by norm_num) hg hu)
  rw [← phase_moments _ (fun _ => Complex.norm_I)] at hh
  have h0 := congrFun hh [(i,e),(j,e)]
  have hn : wordPhase (fun _ : Site L => Complex.I) [(i,e),(j,e)] = -1 := by
    cases e <;> simp [wordPhase]
  rw [XY.rotate,hn,neg_one_mul] at h0
  have h1 : pureMoments ψ [(i,e),(j,e)] = 0 := by
    exact neg_eq_self.mp h0
  simpa [pureMoments] using h1

theorem fixed_y (he : Even (L+3)) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : TorusGround (1/2) 1 g ψ) (i j : Site L) :
    ev ψ (Neel.lateral i * Neel.lateral j) = -ev ψ (Neel.horizontal i * Neel.horizontal j) := by
  simp only [Neel.lateral,Neel.horizontal,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    ev_sub,ev_add,vanish he hg hu hw]
  abel

theorem vertical_pair (ψ : Wave (Site L)) (i j : Site L) :
    ev ψ (Neel.vertical i * Neel.vertical j) = 4*ev ψ (spinZ i * spinZ j) := by
  have hv (x : Site L) : Neel.vertical x = (2:ℂ) • spinZ x := by
    simp only [Neel.vertical,spinZ,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,two_smul]
    module
  rw [hv,hv,Matrix.smul_mul,Matrix.mul_smul,ev_smul,ev_smul]
  ring

theorem third (he : Even (L+3)) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : TorusGround (1/2) 1 g ψ) (hn : i ≠ j) :
    Mirror.bare (-(1/2)) 1 ψ i j = 3 * Mirror.bare 0 1 ψ i j := by
  have hi := dot hn ψ
  rw [Neel.interaction,ev_add,ev_sub,fixed_y he hg hu hw,← fixed_x he hg hu hw,
    vertical_pair,Complex.add_re,Complex.sub_re,Complex.neg_re] at hi
  norm_num [Mirror.bare] at hi ⊢
  linarith only [hi]

theorem third_total (he : Even (L+3)) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : TorusGround (1/2) 1 g ψ) :
    torusEnergy (1/2) 1 g ψ = 3*torusEnergy 0 1 g ψ := by
  simp only [torusEnergy,exchange_eq,neg_zero,third he hg hu hw (neighbor_ne L _ _),
    third he hg hu hw (diag_distinct _ _),← Finset.mul_sum]
  ring

end FiniteSweep
end FrustratedXXZ
