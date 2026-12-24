module

public import J1J2.TorusKernel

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

/-- Staggered physical spin operator (X for false, Z for true) without a sublattice gauge transformation. -/
def staggerSpin (q : Bool) (i : Site L) : Op (Site L) :=
  (color L i:ℂ) • (if q then spinZ i else spinX i)

def magnet (q : Bool) (ψ : Wave (Site L)) :=
  mass ((∑ i, staggerSpin q i) *ᵥ ψ) / (volume L)^2

theorem stagger_adj (q : Bool) (i : Site L) : (staggerSpin q i)ᴴ = staggerSpin q i := by
  cases q <;> simp [staggerSpin,conjTranspose_smul,Instrument.x_adj,spin_adjoint]

theorem stagger_pair (q : Bool) (ψ : Wave (Site L)) (i j : Site L) :
    ev ψ (staggerSpin q i * staggerSpin q j) =
      ev (phased (checkerPhase L) ψ) (Momentum.axis q i * Momentum.axis q j) := by
  let ξ := phased (checkerPhase L) ψ
  have he (w) : ev ξ (wordOp w) = wordPhase (checkerPhase L) w * ev ψ (wordOp w) := by
    exact congrFun (phase_moments (checkerPhase L) checker_norm ψ).symm w
  cases q
  · have hx (a b : Bool) : ev ξ (ladder i a * ladder j b) =
        (color L i:ℂ)*color L j*ev ψ (ladder i a * ladder j b) := by
      simpa [wordPhase,checkerPhase] using he [(i,a),(j,b)]
    change _ = ev ξ (spinX i * spinX j)
    simp only [staggerSpin,Bool.false_eq_true,ite_false,spinX,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,ev_add,ev_smul,hx]
    ring
  · have hc (i : Site L) : conj (checkerPhase L i) * checkerPhase L i = 1 :=
      (mul_comm _ _).trans (unit_mul_conj (checker_norm i))
    have hh (i) : ev ξ (hop i i) = ev ψ (hop i i) := by
      rw [← hop_word,he]; simp [wordPhase,hc]
    have hj : ev ξ (hop i i * hop j j) = ev ψ (hop i i * hop j j) := by
      rw [← joint_word,he]; simp [wordPhase,hc]
    have hm : mass ξ = mass ψ := mass_phase ψ checker_norm
    change _ = ev ξ (Momentum.axis true i * Momentum.axis true j)
    simp only [staggerSpin,Momentum.axis,ite_true,spinZ,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,ev_sub,ev_smul,ev_one,hm,hh,hj]

theorem magnet_full (hl : Even (L+3)) (ht : 0 < t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (hu : g < 1/2) (h : TorusGround t K g ψ) (q : Bool) :
    magnet q ψ = boxMoment q L (twist (inBox L ψ)) := by
  have hr := represent hl ht hk hg hu (h.gauged hl) q
  have he := hr.cross (liftSite L) (liftSite L)
  have hf : project L ∘ liftSite L = id := funext fun x => section_eq x
  rw [hf,kernel_gauge hl] at he
  rw [magnet,boxMoment,square_eq,← Gram.sample_window,Gram.sample_eq,← he]
  have hs : (∑ i : Site L, staggerSpin q i)ᴴ = ∑ i : Site L, staggerSpin q i := by
    simp [conjTranspose_sum,stagger_adj]
  congr 1
  rw [← Complex.ofReal_re (mass _),← ev_square,hs]
  simp only [blockSpin,id_eq,sum_mul,mul_sum,ev_sum,stagger_pair]

theorem finite_control (hl : Even (L+3)) (ht : 0 < t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (hu : g < 1/2) (hp : 0 < Instrument.weight q t K)
    (h : TorusGround t K g ψ) :
    Control L (kernel q (twist (inBox L ψ))) (charge q t K g) := by
  rw [← kernel_gauge hl]
  exact control hl ht hk hg hu hp (h.gauged hl)

theorem window_bounds (hl : Even (L+3)) (ht : 0 < t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (hu : g < 1/2) (hp : 0 < Instrument.weight q t K)
    (h : TorusGround t K g ψ) {n : ℕ} (hn : n ≤ L) :
    magnet q ψ ≤ boxMoment q n (twist (inBox L ψ)) ∧
    boxMoment q n (twist (inBox L ψ)) - magnet q ψ ≤ 4*charge q t K g/((n:ℝ)+3) := by
  have hc := finite_control hl ht hk hg hu hp h
  rw [magnet_full hl ht hk hg hu h,boxMoment,hc.full]
  refine ⟨hc.lower (F:=Square.square n) (card_pos.mp (by rw [site_card]; positivity)),?_⟩
  simpa only [boxMoment,Nat.cast_add,Nat.cast_ofNat] using hc.upper
    (by omega) (by omega) (site_inside n) (site_card n)

end TorusWindow
end FrustratedXXZ
