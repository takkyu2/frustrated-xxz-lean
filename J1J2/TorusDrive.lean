module

public import J1J2.TorusCost
public import J1J2.Atoms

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

variable {w : ℝ}

def blockSpin (q : Bool) (i : X → Site L) := ∑ x, Momentum.axis q (i x)

def test (q a : Bool) (i : X → Site L) :=
  blockSpin q i - blockSpin q (fun x => i x + project L (step a))

theorem adjoint (q : Bool) (i : X → Site L) :
    (blockSpin q i)ᴴ = blockSpin q i := by simp [blockSpin,conjTranspose_sum,Momentum.adj]

theorem gradient (q a : Bool) (i : X ↪ Site L) (s : ℝ) (φ : Wave (Site L)) :
    2*s*(ev φ (test q a i)).re - s^2 * Fintype.card X ≤
      dir (Momentum.mean q φ) (Momentum.mean q φ) := by
  let u := Momentum.mean q φ
  let d (b : Bool) (j : Site L) := u j - u (j+project L (step b))
  have hf : (ev φ (test q a i)).re = ∑ x, d a (i x) := by
    simp only [test,blockSpin,ev_sub,ev_sum,Complex.sub_re,Complex.re_sum,d,u,Momentum.mean,
      sum_sub_distrib]
  have hi : ∑ x, d a (i x) * d a (i x) ≤ ∑ j, d a j * d a j := by
    rw [← sum_map (univ : Finset X) i (fun j => d a j * d a j)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_self_nonneg _
  have hh : 2*s*(∑ x, d a (i x)) - s^2 * Fintype.card X ≤ ∑ x, d a (i x) * d a (i x) := by
    have hs := sum_le_sum (s:=univ) (fun (x : X) _ =>
      (show 2*s*d a (i x)-s^2 ≤ d a (i x)*d a (i x) by linarith only [sq_nonneg (d a (i x)-s)]))
    simpa only [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
      mul_comm (s^2)] using hs
  rw [hf]
  exact (hh.trans hi).trans (single_le_sum
    (f := fun b => ∑ j, d b j * d b j) (fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _)
    (mem_univ a))

theorem perturb (hl : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (hu : g ≤ 1/2) (q a : Bool) (i : X ↪ Site L)
    (hw : w = Instrument.weight q ((1-2*g)*t) ((1-2*g)*K)) :
    Perturbation (residual t K g L) ((w:ℂ) • test q a i)
      (((w * Fintype.card X:ℝ):ℂ) • (1 : Op (Site L))) := by
  refine Eventually.of_forall fun s => ?_
  let B := (w:ℂ) • test q a i
  let C := ((w * Fintype.card X:ℝ):ℂ) • (1 : Op (Site L))
  have hv : Lower (residual t K g L - (s:ℂ) • B + (bend s:ℂ) • C) := by
    apply Lower.normalize
    intro φ hφ
    have hp : 0 ≤ 1-2*g := by linarith
    have hw' : 0 ≤ w := hw.ge.trans' (wpos q (mul_nonneg hp ht) (mul_nonneg hp hk))
    obtain ⟨ξ,hξ,hg'⟩ := gaussian hl ht hk hg hu hφ
    have hd := split_cost hl (mul_nonneg hp ht) (mul_nonneg hp hk) q φ
    rw [← hw] at hd
    have h1 := mul_le_mul_of_nonneg_left (gradient q a i s φ) (show 0 ≤ w/2 by positivity)
    have hb : s^2 / 2 ≤ bend s := by
      unfold bend
      linarith only [mul_nonneg (abs_nonneg s) (sq_nonneg s)]
    have h2 := mul_le_mul_of_nonneg_right hb (show 0 ≤ w*Fintype.card X by positivity)
    simp only [residual,B,C,ev_add,ev_sub,ev_smul,ev_one,hφ,Complex.ofReal_one,mul_one,
      Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re,boxH_ev]
    linarith only [h1,h2,hd,hg',box_lower hξ t K g]
  intro φ
  simpa only [ev_add,ev_sub,ev_smul,Complex.add_re,Complex.sub_re,
    Complex.re_ofReal_mul,B,C] using hv φ

def charge (q : Bool) (t K g : ℝ) :=
  1/4 + irFactor q t K g

theorem charge_nonneg (ht : 0 ≤ t) (hk : 0 ≤ K) (hg : 0 ≤ g)
    (hu : g < 1/2) (hp : 0 < Instrument.weight q t K) : 0 ≤ charge q t K g := by
  have hw := weighted_pos hu hp
  have hs : 0 ≤ Instrument.strength q t K := by cases q <;> simp [Instrument.strength] <;> linarith
  unfold charge irFactor
  positivity

theorem response (hl : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (hu : g < 1/2) (hp : 0 < Instrument.weight q t K)
    (h : BoxGround t K g ψ) (a : Bool) (i j : X ↪ Site L) :
    (ev ψ (blockSpin q i * test q a j)).re ≤ charge q t K g * Fintype.card X := by
  let r := Instrument.weight q ((1-2*g)*t) ((1-2*g)*K)
  have hr : 0 < r := weighted_pos hu hp
  have h0 := (quadratic_kernel (residual_pos _ _ _ _)).mpr ((BoxGround.iff_kernel h.1).mp h)
  have hb : ((r:ℂ) • test q a j).IsHermitian := by
    simp only [test,IsHermitian,conjTranspose_smul,Complex.star_def,
      Complex.conj_ofReal,conjTranspose_sub,adjoint]
  have hh := (perturb hl ht hk hg hu.le q a j (w:=r) rfl).hessian h0 hb (blockSpin q i *ᵥ ψ)
  rw [smul_mulVec,br_smul,br_adj,adjoint,mulVec_mulVec,br_ev,Complex.re_ofReal_mul,
    ev_smul,ev_one,h.1,Complex.ofReal_one,mul_one,Complex.ofReal_re] at hh
  have he := cost h.1 ht hk hg q (Instrument.spread i (fun _ => 1))
  have hs : Momentum.sample q (Instrument.spread i (fun _ => 1)) = blockSpin q i := by
    simp only [Momentum.sample,mode_spread,Complex.ofReal_one,one_smul,blockSpin]
  rw [hs,osc_shift h (adjoint _ _),two_mul,Complex.add_re,spread_square] at he
  simp only [one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  unfold charge irFactor
  rw [show Instrument.weight q ((1-2*g)*t) ((1-2*g)*K) = r by rfl]
  field_simp
  linarith only [he,hh]


end TorusWindow
end FrustratedXXZ
