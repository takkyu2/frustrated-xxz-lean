module

public import XXZ.Turns

/-!
# Gauge covariance of every polynomial in the interacting Hamiltonian derivation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r M R ε : ℝ}

variable {d : Bool}

variable {z : ℂ} {U V : Spot}


namespace Turns

theorem fixed_hit (hz : ‖z‖ = 1) {i : Index} (hi : charge (Expansion.shape i) = 0) (u a : Cell) :
    Turns z (atWord (hit u i a)) (atWord (hit u i a)) := by
  have he : factor z (hit u i a) = 1 := by
    change diff _ = 0 at hi
    rw [factor,hit,phase_relabel]
    change wordPhase (fun _ => z) (Expansion.shape i) = 1
    rw [phase_constant hz,hi,neg_zero,zpow_zero]
  simpa only [he,one_smul] using atom (z := z) (hit u i a)

theorem deriv_single (hz : ‖z‖ = 1) (t K μ : ℝ) (u : Cell) (b : Bool) :
    Turns z (heat t K μ (letter u b)) (factor z [(u,b)] • heat t K μ (letter u b)) := by
  let H (i : Index) (a : Cell) := atWord (hit u i a) * letter u b - letter u b * atWord (hit u i a)
  have he : heat t K μ (letter u b) =
      ∑ i, Expansion.field t K μ 0 i • ∑ a ∈ support i, H i a := by
    have hu : hamiltonian t K μ = Expansion.total (Expansion.field t K μ 0) := by
      funext L
      simp [field_total,fieldOp]
    unfold heat
    rw [hu]
    funext L x
    change adOp _ (ladder (shiftMap L x u) b) = _
    rw [onSites,ad_letter]
    simp [H,atWord,letter,adOp]
  rw [he,smul_sum]
  refine sum _ fun i _ => ?_
  by_cases hi : Expansion.field t K μ 0 i = 0
  · rw [hi,zero_smul,smul_zero]; exact zero _
  rw [smul_comm]
  apply scale
  rw [smul_sum]
  refine sum _ fun a _ => ?_
  have hh := fixed_hit hz (field_neutral t K μ i hi) u a
  have hl := single z u b
  unfold H
  rw [smul_sub,← mul_smul_comm,← smul_mul_assoc]
  exact (hh.product hl).sub (hl.product hh)

theorem step (h : Turns z A U) (hz : ‖z‖ = 1) (t K μ : ℝ) :
    Turns z (heat t K μ A) (heat t K μ U) := by
  have hs (a : ℂ) (B : Spot) : heat t K μ (a • B) = a • heat t K μ B := d_smul _ _ _
  induction h with
  | atom u =>
    rw [hs]
    induction u with
    | nil =>
      simp only [atWord_one,heat,localD_eq,mul_one,one_mul,sub_self,smul_zero]
      exact zero _
    | cons i u ih =>
      obtain ⟨x,b⟩ := i
      have he : factor z ((x,b)::u) = factor z [(x,b)] * factor z u := by
        simp [factor,wordPhase]
      have hu (C D : Spot) : heat t K μ (C*D) = heat t K μ C * D + C * heat t K μ D := d_mul _ _ _
      rw [he,atWord_step,hu,smul_add]
      have key {D F : Spot} {p q : ℂ} (a : Turns z D (p • D)) (b : Turns z F (q • F)) :
          Turns z (D*F) ((p*q) • (D*F)) := by
        rw [← smul_smul,← mul_smul_comm,← smul_mul_assoc]; exact a.product b
      exact (key (deriv_single hz _ _ _ _ _) (atom _)).plus (key (single z _ _) ih)
  | plus _ _ ha hb => rw [map_add,map_add]; exact ha.plus hb
  | scale _ c ha => rw [hs,hs]; exact ha.scale _

theorem act (h : Turns z A U) (hz : ‖z‖ = 1) (t K μ : ℝ) (p : P) :
    Turns z (actP t K μ p A) (actP t K μ p U) := by
  induction p using poly_ind with
  | hc a => rw [act_const,act_const]; exact h.real _
  | ha p q ih ik => rw [act_sum,act_sum]; exact ih.plus ik
  | hx p ih => rw [act_mul,act_mul,act_X]; exact ih.step hz _ _ _

theorem full_eqn (h : Turns z A U) (hz : ‖z‖ = 1) (hw : Minimizes t K μ ω) :
    full t K μ (phase z ω) A = full t K μ ω U :=
  LinearMap.ext fun p => (h.adj.product (h.act hz _ _ _ p)).read hz hw

end Turns

end XY.Square.Pulse
