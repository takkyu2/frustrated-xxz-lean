module

public import J1J2.TorusWindow
public import J1J2.Cost
public import XXZ.RebatePauli
public import J1J2.Eigen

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

theorem half_bound (hm : mass φ = 1) (ha : HalfSpin P) (hb : HalfSpin Q) :
    |(ev φ (Pᴴ * Q)).re| ≤ 1/4 := by
  have he (u : ℝ) := Gram.compare_op (rep_pure φ) P Q 1 u
  simp only [moment_pure,show Pᴴ * P = _ from ha,show Qᴴ * Q = _ from hb,
    ev_smul,ev_one,hm,Complex.ofReal_one,mul_one,Complex.ofReal_re] at he
  rw [abs_le]
  constructor <;> linarith only [he 1,he (-1)]

theorem local_x (hm : mass φ = 1) (t : ℝ) (hk : 0 ≤ K)
    (u : X → ℝ) {i j : X} (hne : i ≠ j) :
    (ev φ (osc (Instrument.mode spinX u) (piece t K (2*K) i j))).re ≤
      (2*|t|+K)/2*((u i)^2+(u j)^2) := by
  have ha : (Instrument.skewY i)ᴴ = -Instrument.skewY i := by simp [Instrument.skewY,conjTranspose_smul,ladder_adj,← smul_neg]
  have hx := half_bound hm (skew_square i) (skew_square j)
  have hy := half_bound hm (half_z i) (half_z j)
  rw [ha,neg_mul,show ev φ (-(Instrument.skewY i * Instrument.skewY j)) = -ev φ (Instrument.skewY i * Instrument.skewY j) by
      rw [← neg_one_smul ℂ,ev_smul,neg_one_mul],Complex.neg_re] at hx
  rw [spin_adjoint] at hy
  rw [osc_x _ _ _ hne,ev_add,Complex.add_re,ev_smul,ev_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    rw [abs_neg] at hx
    exact Instrument.angle_bound _ _ _ _ _ _ ht hk hx hy
  rw [abs_of_nonpos ht]
  linarith only [Instrument.angle_bound _ _ (u i) (-u j) _ _ (neg_nonneg.mpr ht) hk hx hy]

theorem local_z (hm : mass φ = 1) (t K : ℝ)
    (u : X → ℝ) (i j : X) :
    (ev φ (osc (Instrument.mode spinZ u) (piece t K (2*K) i j))).re ≤
      4*|t| *((u i)^2+(u j)^2) := by
  have hh (a b : X) : |(ev φ (hop a b)).re| ≤ 1 := by
    rw [← hop_word]
    exact (Complex.abs_re_le_norm _).trans ((moment_bound _ φ).trans_eq hm)
  rw [osc_z,ev_smul,Complex.re_ofReal_mul,ev_add,Complex.add_re]
  have hc := (abs_add_le _ _).trans (add_le_add (hh i j) (hh j i))
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (u i - u j))]
  apply (mul_le_mul_of_nonneg_left hc (by positivity)).trans
  linarith only [mul_nonneg (abs_nonneg t) (sq_nonneg (u i + u j))]

theorem axis_cost (hm : mass ψ = 1) (t : ℝ) (hk : 0 ≤ K)
    (q : Bool) (u : Site L → ℝ) {i j : Site L} (hne : i ≠ j) :
    (ev ψ (osc (Momentum.sample q u) (edgeH t K i j))).re ≤
      Instrument.strength q |t| K / 4*((u i)^2+(u j)^2) := by
  have he (A : Op (Site L)) : osc A (edgeH t K i j) = osc A (piece t K (2*K) i j) := by
    rw [edgeH,osc,ad_linear,ad_smul,show adOp A 1 = 0 by simp [adOp],smul_zero,add_zero]
    rfl
  rw [he]
  cases q
  · rw [show Instrument.strength false |t| K / 4 = (2*|t|+K)/2 by
      simp [Instrument.strength]; ring]
    exact local_x hm t hk u hne
  · let v x := u x * color L x
    have hv : Momentum.sample true u = Instrument.mode spinZ v := by
      simp only [Momentum.sample,axis,Instrument.mode,ite_true,smul_smul,v,Complex.ofReal_mul]
    have hs (x) : v x ^ 2 = u x ^ 2 := by
      rw [show v x = u x * color L x by rfl,mul_pow,sq (color L x),color_unit,mul_one]
    have ha := local_z hm t K v i j
    rw [hs,hs] at ha
    rw [hv,show Instrument.strength true |t| K / 4 = 4*|t| by
      simp [Instrument.strength]; ring]
    exact ha

theorem layer_cost (hm : mass ψ = 1) (t : ℝ) (hk : 0 ≤ K)
    (q : Bool) (u : Site L → ℝ) (v : Bool → Cell)
    (hne : ∀ i a, i ≠ i + project L (v a)) :
    (ev ψ (osc (Momentum.sample q u) (layerH L v t K))).re ≤
      Instrument.strength q |t| K * ∑ i, (u i)^2 := by
  let A := Momentum.sample q u
  have he : osc A (layerH L v t K) =
      ∑ a, ∑ i, osc A (edgeH t K i (i + project L (v a))) := by
    simp only [osc,layerH,ad_sum,sum_neg_distrib]
  rw [he,ev_sum,Complex.re_sum]
  simp only [ev_sum,Complex.re_sum]
  refine le_trans (sum_le_sum (fun a _ => sum_le_sum
    (fun i _ => axis_cost hm t hk q u (hne i a)))) ?_
  have hs (a) : ∑ i, (u (i+project L (v a)))^2 = ∑ i, (u i)^2 :=
    Equiv.sum_comp (Equiv.addRight _) (fun i => (u i)^2)
  simp only [← mul_sum,sum_add_distrib,hs,Fintype.sum_bool]
  exact le_of_eq (by ring)

theorem diag_distinct (i : Site L) (a : Bool) : i ≠ i + project L (diagStep a) := by
  intro he
  have hs := congrArg Prod.fst (left_eq_add.mp he)
  cases a <;> simp [project,diagStep,step,coord_one] at hs

theorem cost (hm : mass ψ = 1) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (q : Bool) (u : Site L → ℝ) :
    (ev ψ (osc (Momentum.sample q u) (boxH L t K g))).re ≤
      (1+g) * Instrument.strength q t K * ∑ i, (u i)^2 := by
  have he := layer_cost hm t hk q u step (neighbor_ne L)
  have hd := layer_cost hm (-t) hk q u diagStep diag_distinct
  rw [abs_of_nonneg ht] at he
  rw [abs_neg,abs_of_nonneg ht] at hd
  rw [boxH,osc_both,ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul]
  linarith only [he,mul_le_mul_of_nonneg_left hd hg]


theorem osc_shift (hg : BoxGround t K g ψ) {P : Op (Site L)} (hp : Pᴴ = P) :
    ev ψ (osc P (boxH L t K g)) =
      2 * ev (P *ᵥ ψ) (residual t K g L) := by
  let H := residual t K g L
  have hz : H *ᵥ ψ = 0 := (BoxGround.iff_kernel hg.1).mp hg
  have hm : adOp P H = adOp P (boxH L t K g) := by
    rw [show H = boxH L t K g - _ by rfl,ad_sub,ad_smul,
      show adOp P 1 = 0 by simp [adOp],smul_zero,sub_zero]
  have he : ev ψ (P*P*H) = 0 := by
    rw [← br_ev,← mulVec_mulVec,hz,mulVec_zero]
    simp [br]
  have hh := ev_adjoint ψ (P*P*H)
  rw [conjTranspose_mul,conjTranspose_mul,hp,show Hᴴ=H from (residual_pos _ _ _ _).isHermitian.eq,he,map_zero] at hh
  have hi : osc P H = P*H*P + P*H*P - P*P*H - H*(P*P) := by
    unfold osc adOp
    noncomm_ring
  rw [osc,← hm,← osc,hi,ev_post,hp,ev_sub,ev_sub,ev_add,he,hh,two_mul,sub_zero,sub_zero]


end TorusWindow
end FrustratedXXZ
