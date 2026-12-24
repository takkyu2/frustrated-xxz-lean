module

public import XXZ.Upper
public import XY.Kubo

/-!
# Axis covariance of the full zero-temperature resolvent and uniqueness of optical limits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

variable {X : Type} [Fintype X] {t K μ : ℝ} {L : ℕ} {ψ : Wave (Site L)}

theorem move_inverse {e : Equiv.Perm X} {A : Op X} (h : MovesOp e A A) :
    MovesOp e A⁻¹ A⁻¹ := by
  let U := transfer e
  let V := transfer e.symm
  have huv : U * V = 1 := transfer_inverse _
  have hvu : V * U = 1 := transfer_inverse e.symm
  have hc : A * U = U * A := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp only [U, transfer_action, h v]
  have hi := congrArg Inv.inv hc
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hvu] at hi
  have hr : A⁻¹ * U = U * A⁻¹ := by
    calc
      _ = U * (V * A⁻¹) * U := by rw [← Matrix.mul_assoc,huv,one_mul]
      _ = _ := by rw [hi,Matrix.mul_assoc,Matrix.mul_assoc,hvu,mul_one]
  intro v
  rw [← transfer_action,← transfer_action,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hr]

theorem move_interaction {p : Equiv.Perm (Site L)} {q : Equiv.Perm Bool}
    (hp : PreservesSteps p q) : MovesOp p (interaction L) (interaction L) := by
  refine MovesOp.sum p fun x => MovesOp.sum q fun a => ?_
  simp only [densityBond, ← hp x a]
  exact (MovesOp.edge p x x).mul (.edge _ _ _)

theorem move_H {p : Equiv.Perm (Site L)} {q : Equiv.Perm Bool}
    (hp : PreservesSteps p q) (t K μ : ℝ) :
    MovesOp p (hamiltonian t K μ L) (hamiltonian t K μ L) :=
  (hp.ham t μ).add (MovesOp.smul _ (move_interaction hp))

theorem exchange_energy (t K μ : ℝ) (ψ : Wave (Site L)) :
    energy t K μ L (move (exchangeAxes L) ψ) = energy t K μ L ψ :=
  congrArg Complex.re ((move_H (square_steps L) t K μ).expectation ψ)


theorem Ground.involution (hg : Ground t K μ L ψ) (ht : 0 < t) (e : Equiv.Perm (Site L))
    (hi : Function.Involutive e) (he : energy t K μ L (move e ψ) = energy t K μ L ψ) :
    move e ψ = ψ := by
  have hv : AtEnergy t K μ (energy t K μ L ψ) L (move e ψ) := by
    rw [← hg.iff_eigen,move_mass,hg.1,mul_one,he]
  let v := move e ψ - ψ
  have ha : AtEnergy t K μ (energy t K μ L ψ) L v := by
    simpa only [one_smul] using hv.combo hg.eigen 1 1
  have hb := hg.modulus_eigen ht ha
  suffices hz : v = 0 from sub_eq_zero.mp hz
  funext σ
  have hs : v (σ ∘ e) = -v σ := by
    have he' : σ ∘ e ∘ e = σ := funext (fun x => congrArg σ (hi x))
    simp only [v,Pi.sub_apply,move,Function.comp_assoc,he',neg_sub]
  have hc := ha.combo hb (XY.modulus v σ) (v σ)
  have hq : e ∈ preserveZero _ := swaps_generate _ (hg.zero_hop ht hc) e
  have hz := hq σ (by simp [mul_comm])
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,XY.modulus,hs,norm_neg,mul_neg,
    sub_eq_zero] at hz
  by_contra hn
  have hw : v σ ≠ 0 := hn
  have hp : (‖v σ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hw)
  exact mul_ne_zero hp hw (by linear_combination -hz/2)

theorem Ground.axes (hg : Ground t K μ L ψ) (ht : 0 < t) : move (exchangeAxes L) ψ = ψ :=
  hg.involution ht _ exchangeAxes_twice (exchange_energy _ _ _ _)

theorem Ground.axis_eq (hg : Ground t K μ L ψ) (ht : 0 < t) (k : Bool) :
    axisPair ψ k = G (inBox L ψ) := by
  cases k
  · rfl
  have he := move_moment (exchangeAxes L) ψ [(0,true),(project L (step false),false)]
  rw [hg.axes ht] at he
  simpa [axisPair,G,corr,inBox,exchange_step,show exchangeAxes L 0 = 0 from rfl]
    using congrArg Complex.re he

theorem Ground.kubo_axes (hg : Ground t K μ L ψ) (ht : 0 < t) (ν : ℝ) (a : Bool) :
    kubo t K μ (!a) ν L ψ = kubo t K μ a ν L ψ := by
  let p := exchangeAxes L
  let H := shifted t K μ (energy t K μ L ψ) L
  let R := H * (H ^ 2 + ((ν : ℂ) ^ 2) • (1 : Op (Site L)))⁻¹
  have he : move p ψ = ψ := hg.axes ht
  have hh : MovesOp p H H := (move_H (square_steps L) t K μ).sub
    (MovesOp.smul _ (.one _))
  have hr : MovesOp p R R :=
    hh.mul (move_inverse ((hh.pow 2).add (MovesOp.smul _ (.one _))))
  have hc : MovesOp p (∑ x, bond L x a) (∑ x, bond L x (!a)) :=
    MovesOp.sum p fun x => (square_steps L).bond_eq x a
  have hb := hc.expectation ψ
  rw [he] at hb
  have hj : move p (current t L a *ᵥ ψ) = current t L (!a) *ᵥ ψ := by
    rw [← ((square_steps L).flux t a ψ), hg.axes ht]
    rfl
  have hv := hr.expectation (current t L a *ᵥ ψ)
  rw [hj] at hv
  unfold kubo
  dsimp only
  rw [hb]
  exact congrArg (fun z : ℂ => (2*t*(ev ψ (∑ x, bond L x a)).re - 2*z.re) / volume L) hv

section Optical

open Real Set

variable {ν P D E : ℝ} {ω : State} {k : Bool}

def BoxResponse (t K μ : ℝ) (k : Bool) (ν Q : ℝ) :=
  ∀ ε, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Ground t K μ L ψ → |kubo t K μ k ν L ψ - Q| < ε

theorem BoxResponse.tendsto (h : BoxResponse t K μ k ν P)
    {ψ : ∀ L, Wave (Site L)} (hg : ∀ L, Ground t K μ L (ψ L)) :
    Tendsto (fun L => kubo t K μ k ν L (ψ L)) atTop (𝓝 P) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h ε he] with L hL
  rw [Real.dist_eq]
  exact hL _ (hg L)

theorem Optical.unique (h : Optical t K μ k D) (e : Optical t K μ k E) : D = E := by
  obtain ⟨f,hf,hd⟩ := h
  obtain ⟨g,hg,he⟩ := e
  choose ψ hψ using exists_ground t K μ
  have hfg : f =ᶠ[𝓝[>] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with ν hν
    exact tendsto_nhds_unique (BoxResponse.tendsto (hf ν hν) hψ)
      (BoxResponse.tendsto (hg ν hν) hψ)
  exact tendsto_nhds_unique (hd.congr' hfg) he

theorem Optical.drude_eq (h : Optical t K μ k D) : drude t K μ k = D := by
  have he : {x | Optical t K μ k x} = {D} := by
    ext x
    exact ⟨fun e => Optical.unique e h,fun e => (show x = D from e).symm ▸ h⟩
  rw [drude,he,csInf_singleton]

theorem Optical.iff_eq (h : Optical t K μ k D) (x : ℝ) :
    Optical t K μ k x ↔ x = drude t K μ k := by
  rw [h.drude_eq]
  exact ⟨fun e => e.unique h,fun e => e.symm ▸ h⟩

theorem optical_axes (ht : 0 < t) (a : Bool) (D : ℝ) :
    Optical t K μ (!a) D ↔ Optical t K μ a D := by
  constructor <;> rintro ⟨f,hf,hd⟩ <;> refine ⟨f,?_,hd⟩ <;> intro ν hn ε he <;>
    filter_upwards [hf ν hn ε he] with L hL <;> intro ψ hg
  · rw [← hg.kubo_axes ht ν a]
    exact hL _ hg
  · rw [hg.kubo_axes ht ν a]
    exact hL _ hg

theorem drude_axes (ht : 0 < t) (K μ : ℝ) :
    drude t K μ false = drude t K μ true := by
  have he : {D | Optical t K μ true D} = {D | Optical t K μ false D} := by
    ext D
    exact optical_axes ht false D
  rw [drude,drude,he]

end Optical

end XY.Square
