module

public import XXZ.TwistGate

/-!
# Masking oriented bonds and adding single-site counterterms
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

open Spectral
variable {z : ℂ} {D E : Spot}

open Disk
variable {f : Mask} {e : Bool} {s r : ℝ} {L : ℕ}

def feed (t : ℝ) (e : Bool) (b c : ℝ) : Spot := t • inserted false e b c

theorem feed_probe (t : ℝ) (e : Bool) (b c : ℝ) : Probe false (feed t e b c) :=
  (insert_probe e b c).scale t

def output (f : Mask) (e : Bool) (L : ℕ) (x : Site L) (d : Bool) : ℝ :=
  if d = e then f L x else 0

theorem output_small (hf : SmallMask f) (e : Bool) (L : ℕ) (x : Site L) (d : Bool) :
    |output f e L x d| ≤ 1 := by
  unfold output
  split
  · exact hf _ _
  simp

theorem current_sum (t : ℝ) (f : Mask) (e : Bool) (L : ℕ) :
    t • spread f (spinCurrent false e) L =
    ∑ x, ∑ d, (t * output f e L x d) • jy x (x+project L (step d)) := by
  rw [spread_real,smul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp [output,mul_ite,ite_smul,current_at,smul_smul]

theorem edge_drive (t μ s : ℝ) (f : Mask) (e : Bool) (L : ℕ) :
    base t (2*t) μ L + s • (t • spread f (spinCurrent false e) L) + s^2 • costOp t L =
    (∑ i, ∑ d, perturbed i (i+project L (step d)) t s (output f e L i d)) +
      (μ-4*t) • numOp (Site L) := by
  rw [base_iso,current_sum,cost_at]
  simp only [edges,perturbed,smul_sum,sum_add_distrib]
  abel

theorem edge_drive_gen (ht : 0 ≤ t) (hr : 0 ≤ r) (hs : |2*s| < 1) (hf : SmallMask f)
    (μ : ℝ) (e : Bool) (L : ℕ) :
    Generates (changeBasis (r • (base t (2*t) μ L +
      s • (t • spread f (spinCurrent false e) L) + s^2 • costOp t L))) := by
  rw [edge_drive,smul_add,basis_add,smul_sum,basis_sum]
  apply Generates.add
  · apply Generates.sum
    intro i _
    rw [smul_sum,basis_sum]
    exact Generates.sum _ fun d _ =>
      perturbed_gen (neighbor_ne _ _ _) ht hr hs (output_small hf _ _ _ _)
  rw [smul_smul,numOp,smul_sum,basis_sum]
  exact Generates.sum _ fun i _ => by rw [← Complex.coe_smul]; exact number_gen _ _

theorem feed_gen (ht : 0 ≤ t) (hr : 0 ≤ r) (hs : |2*s| < 1) (hf : SmallMask f)
    (μ : ℝ) (e : Bool) (b c : ℝ) (L : ℕ) :
    Generates (changeBasis (r • (base t (2*t) μ L +
      s • spread f (feed t e b c) L + s^2 • costOp t L))) := by
  let U := b • exciter false 0 + c • exciter false (step e)
  have hu : Drive false U := ((drive ..).real _).add ((drive ..).real _)
  have he : spread f (feed t e b c) L =
      t • spread f (spinCurrent false e) L - t • spread f U L := by
    rw [feed,inserted,← Complex.coe_smul,map_smul,map_sub,Complex.coe_smul,smul_sub]
    rfl
  have hx : r • (base t (2*t) μ L + s • spread f (feed t e b c) L + s^2 • costOp t L) =
      r • (base t (2*t) μ L + s • (t • spread f (spinCurrent false e) L) + s^2 • costOp t L) +
        (-r*s*t) • spread f U L := by rw [he]; module
  rw [hx,basis_add]
  exact (edge_drive_gen ht hr hs hf _ _ _).add (hu.allowed f _ _)

end Iso

end XY.Square.Pulse
