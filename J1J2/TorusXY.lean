module

public import J1J2.TorusLimit

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset


namespace TorusWindow

open Pulse.Axis
open scoped ComplexOrder
variable {L : ℕ} {t K g : ℝ} {ψ : Wave (Site L)} {q : Bool}
  {X : Type} [Fintype X] {φ : Wave X} {P Q : Op X}

def staggerY (i : Site L) : Op (Site L) :=
  (color L i:ℂ) • ((-Complex.I) • Instrument.skewY i)

def magnetY (ψ : Wave (Site L)) :=
  mass ((∑ i, staggerY i) *ᵥ ψ) / (volume L)^2

theorem y_adjoint (i : Site L) : (staggerY i)ᴴ = staggerY i := by
  simp only [staggerY,Instrument.skewY,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    map_neg,Complex.conj_I,neg_neg,conjTranspose_sub,ladder_adj,Bool.not_true,Bool.not_false]
  rw [← neg_sub (ladder i true),smul_neg,neg_smul,smul_neg]

theorem xy (hl : Even (L+3)) (ht : 0 < t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (hu : g < 1/2) (h : TorusGround t K g ψ) :
    magnet false ψ = magnetY ψ := by
  have he := phase_identical ((h.turn Complex.norm_I).unique h hl ht hk hg hu)
  rw [← phase_moments _ (fun _ => Complex.norm_I)] at he
  have ha (i j : Site L) (b : Bool) : ev ψ (ladder i b * ladder j b) = 0 := by
    have hx := congrFun he [(i,b),(j,b)]
    cases b <;> simp [rotate,wordPhase,pureMoments] at hx <;> linear_combination -hx / 2
  have hp (i j : Site L) :
      ev ψ (staggerSpin false i * staggerSpin false j) = ev ψ (staggerY i * staggerY j) := by
    simp only [staggerSpin,Bool.false_eq_true,ite_false,spinX,staggerY,Instrument.skewY,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
      ev_add,ev_sub,ev_smul,ha]
    push_cast
    linear_combination
      (color L i:ℂ)*color L j*(ev ψ (ladder i true * ladder j false) +
        ev ψ (ladder i false * ladder j true))/4 * Complex.I_sq
  have hs : (∑ i : Site L, staggerSpin false i)ᴴ = ∑ i : Site L, staggerSpin false i := by
    simp [conjTranspose_sum,stagger_adj]
  have hy : (∑ i : Site L, staggerY i)ᴴ = ∑ i : Site L, staggerY i := by
    simp [conjTranspose_sum,y_adjoint]
  unfold magnet magnetY
  congr 1
  apply Complex.ofReal_injective
  rw [← ev_square,← ev_square,hs,hy]
  simp only [sum_mul,mul_sum,ev_sum,hp]

variable {N : ℕ → ℕ} {φs : ∀ n, Wave (Site (N n))} {ω : State} {u v w : ℕ → ℝ}

theorem Boxes.components (b : Boxes N φs u v w) (hs : converges φs ω)
    (ht : Tendsto u atTop (𝓝 t)) (hk : Tendsto v atTop (𝓝 K)) (hg : Tendsto w atTop (𝓝 g))
    (hu : g < 1/2) (hp : 0 < t) :
    Tendsto (fun n => magnet false (φs n)) atTop (𝓝 (bX ω)) ∧
    Tendsto (fun n => magnetY (φs n)) atTop (𝓝 (bY ω)) ∧
    (0 < K → Tendsto (fun n => magnet true (φs n)) atTop (𝓝 (bZ ω))) := by
  have he := b.full_limit hs ht hk hg hu (q:=false) (by simp [Instrument.weight,hp])
  rw [show atom false (twist ω) = bX ω from x_twist _] at he
  refine ⟨he,?_,fun hK => ?_⟩
  · rw [show bY ω = bX ω by change bX (XY.phase Complex.I ω) = _; rw [b.rotation hs]]
    exact he.congr fun n => xy (b.even n) (b.pos n) (b.vertical n) (b.diag n) (b.upper n) (b.ground n)
  · rw [← z_twist]
    exact b.full_limit hs ht hk hg hu hK

end TorusWindow
end FrustratedXXZ
