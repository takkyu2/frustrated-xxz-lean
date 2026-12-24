module

public import XXZ.PatchOp

/-!
# Locality of arbitrarily high orders of the interacting derivation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B C : Spot} {G : BulkOp}

def onSites (G : BulkOp) : Spot := fun L _ => G L

def localD (G : BulkOp) : Module.End ℝ Spot where
  toFun A := onSites G * A - A * onSites G
  map_add' := by intros; noncomm_ring
  map_smul' := by intros; simp [smul_sub]

theorem localD_eq (G : BulkOp) (A : Spot) :
    localD G A = onSites G * A - A * onSites G := rfl

theorem d_mul (G : BulkOp) (A B : Spot) :
    localD G (A*B) = localD G A * B + A * localD G B := by
  simp only [localD_eq]
  noncomm_ring

theorem d_smul (G : BulkOp) (z : ℂ) (A : Spot) :
    localD G (z • A) = z • localD G A := by simp [localD_eq,smul_sub]

theorem d_star (hs : star G = G) (A : Spot) :
    star (localD G A) = -localD G (star A) := by
  have hh : star (onSites G) = onSites G := by
    funext L x
    exact congrFun hs L
  simp [localD_eq,hh]

theorem d_spread (G : BulkOp) (f : Mask) (A : Spot) :
    comm G (spread f A) = spread f (localD G A) := by
  funext L
  simp [spread,comm_apply,bracket,localD_eq,onSites,smul_sub,sum_sub_distrib,sum_mul,mul_sum]

theorem d_power (G : BulkOp) (f : Mask) (A : Spot) (n : ℕ) :
    (comm G ^ n) (spread f A) = spread f ((localD G ^ n) A) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ' (localD _),mul_apply_eq_comp,mul_apply_eq_comp,ih,d_spread]

theorem spread_adj (A : Spot) (f : Mask) : star (spread f A) = spread f (star A) := by
  funext L
  simp [spread,star_sum]

theorem PatchOp.d_single (t K μ : ℝ) (u : Cell) (b : Bool) :
    PatchOp (localD (base t K μ) (letter u b)) := by
  let H (i : Index) (a : Cell) := atWord (hit u i a) * letter u b - letter u b * atWord (hit u i a)
  have he : localD (base t K μ) (letter u b) =
      -∑ i, Expansion.field t K μ 0 i • ∑ a ∈ support i, H i a := by
    rw [base_eq]
    funext L x
    simp only [localD_eq,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,onSites,neg_mul,mul_neg,letter]
    rw [neg_sub_neg,← neg_sub]
    congr 1
    change adOp _ (ladder (shiftMap L x u) b) = _
    rw [ad_letter]
    simp [H,atWord,letter,adOp]
  rw [he]
  refine (PatchOp.sum _ fun i _ => (PatchOp.sum _ fun a _ => ?_).scale _).neg
  exact ((atom _).times (single _ _)).sub ((single _ _).times (atom _))

theorem PatchOp.der (h : PatchOp A) (t K μ : ℝ) : PatchOp (localD (base t K μ) A) := by
  induction h with
  | atom u =>
    induction u with
    | nil => simp [atWord_one,localD_eq,PatchOp.zero]
    | cons z u ih =>
      rw [atWord_step,d_mul]
      exact ((d_single _ _ _ _ _).times (atom _)).plus ((single _ _).times ih)
  | plus _ _ ha hb => rw [map_add]; exact ha.plus hb
  | scale _ z ha => rw [d_smul]; exact ha.scale _

theorem PatchOp.power (h : PatchOp A) (t K μ : ℝ) (n : ℕ) :
    PatchOp ((localD (base t K μ) ^ n) A) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact ih.der _ _ _

theorem Passive.still (h : Passive G w) (ha : PatchOp A) :
    localMean w (localD G A) = 0 := by
  change w (spread _ (localD G A)) = 0
  rw [← d_spread]
  exact h.fixed _ ha.extensive

end XY.Square.Pulse
