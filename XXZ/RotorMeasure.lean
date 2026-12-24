module

public import XXZ.TorOrder
public import XY.TrialEstimate

/-!
# Three measured Pauli products give the exact centered energy of a torus trial
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.RotorBox

open Finset Matrix

variable {X : Type} [Fintype X] {L : ℕ} {t K x y z : ℝ} {ψ : Wave (Site L)}

def Read (ψ : Wave X) (i j : X) (x y z : ℝ) : Prop :=
  ev ψ (pauliX i * pauliX j) = x ∧ ev ψ (skewY i * skewY j) = y ∧ ev ψ (pauliZ i * pauliZ j) = z

def Sample (ψ : Wave (Site L)) (x y z : ℝ) : Prop :=
  mass ψ = 1 ∧ ∀ e : Edge L, Read ψ e.1 (tip e) x y z

theorem Read.swap {φ : Wave X} {i j : X} (h : Read φ i j x y z) : Read φ j i x y z := by
  rw [Read,(x_x j i).eq,(y_y j i).eq,(z_z j i).eq]
  exact h

theorem Read.bonds {φ : Wave X} {i j : X} (h : Read φ i j x y z) (hn : i ≠ j) (hu : mass φ = 1) :
    4*pair (pureMoments φ) i j = x-y ∧
    4*joint (pureMoments φ) i j =
      z-1 + 2*pair (pureMoments φ) i i + 2*pair (pureMoments φ) j j := by
  constructor
  · rw [pair_xy _ hn,ev_sub,h.1,h.2.1,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
  · have he := congrArg Complex.re h.2.2
    simp only [pauliZ,mul_sub,sub_mul,one_mul,mul_one,Matrix.mul_smul,Matrix.smul_mul,
      ev_sub,ev_one,ev_smul,hu,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_one,Complex.one_re,
      Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat] at he
    rw [joint_pure,pair_pure,pair_pure]
    linarith only [he]

theorem trial (h : Sample ψ x y z) (t K : ℝ) :
    K/2 + t*(x-y) - K*z/2 ≤ boxPressure t K (2*K) L := by
  obtain ⟨η,hη⟩ := exists_ground t K (2*K) L
  rw [hη.pressure,le_div_iff₀ (volume_pos L)]
  have hn (a : Bool) : ∑ i : Site L, pair (pureMoments ψ) (i+project L (step a)) (i+project L (step a)) =
      totalN L (pureMoments ψ) := Equiv.sum_comp (Equiv.addRight _) (fun i => pair _ i i)
  have hb (i : Site L) (a : Bool) := (h.2 (i,a)).bonds (neighbor_ne L i a) h.1
  have hc (a : Bool) : ∑ i : Site L, joint (pureMoments ψ) i (i+project L (step a)) =
      (volume L*(z-1)+4*totalN L (pureMoments ψ))/4 := by
    rw [eq_div_iff (by norm_num : (4:ℝ) ≠ 0),mul_comm,Finset.mul_sum]
    have hz (i : Site L) := (hb i a).2
    simp only [tip] at hz
    simp_rw [hz]
    rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hn,
      sum_const,card_univ,nsmul_eq_mul]
    unfold totalN volume
    ring
  have hg := hη.2 _ h.1
  rw [← total_pure _ _ _ _ ψ,total,XY.total,countPairs,sum_comm (f := fun i a =>
    joint (pureMoments ψ) i (i+project L (step a)))] at hg
  have hd (i : Site L) (a : Bool) : pair (pureMoments ψ) i (i+project L (step a)) = (x-y)/4 := by
    exact (eq_div_iff (by norm_num : (4:ℝ) ≠ 0)).mpr ((mul_comm _ _).trans (hb i a).1)
  simp only [hc,hd,sum_sub_distrib,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
    ← Finset.mul_sum] at hg
  unfold volume totalN at *
  linarith only [hg]

theorem comparison (t K : ℝ) (h : ∀ L : ℕ, 2 ∣ L+3 → ∃ ψ : Wave (Site L), Sample ψ x y z) :
    K/2 + t*(x-y) - K*z/2 ≤ pressure t K (2*K) := by
  have hl : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  apply ge_of_tendsto ((box_pressure_limit t K (2*K)).comp hl)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨ψ,hψ⟩ := h (2*n+1) (by omega)
  exact trial hψ _ _

end XY.Square.RotorBox
