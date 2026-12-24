module

public import XXZ.CurrentRule

/-!
# A nonzero longitudinal field controls the nearest-neighbour transverse difference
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

variable {e : Bool} {f : Curve}

theorem size_scale (t K μ : ℝ) (ω : State) (A : Spot) (r : ℝ) :
    size t K μ ω (r • A) = r^2 * size t K μ ω A := by
  rw [size,dot_real,dot_scaled,size,pow_two,mul_assoc]

theorem live_scale (ha : Probe d A) (hw : Minimizes t K μ ω) (r : ℝ) :
    live t K μ (r • A) ω = r^2 * live t K μ A ω := by
  have he : full t K μ ω (r • A) = r^2 • full t K μ ω A := by
    refine LinearMap.ext fun p => ?_
    rw [LinearMap.smul_apply,full_eq,full_eq,map_smul,star_smul,star_trivial,smul_mul_assoc,
      mul_smul_comm,map_smul,map_smul]
    simp only [smul_eq_mul,pow_two,mul_assoc]
  have hh := scale_form (ha.realizes hw) (sq_nonneg r)
  exact tendsto_nhds_unique (read_limit (ha.scale r).patch hw)
    (((read_limit ha.patch hw).const_mul (r^2)).congr (fun n =>
      same_form hh ((ha.scale _).realizes hw) he.symm (high_bank n)))

theorem subtracted_size (hr : Region t (2*t) μ) (hw : AlignedState t (2*t) μ ω)
    (hη : Minimizes t (2*t) μ η) (hm : transverse η = M t (2*t) μ)
    (e : Bool) (hb : b+c = larmor t μ) :
    size t (2*t) μ (turnY η) (inserted false e b c) ≤
    size t (2*t) μ (turnY ω) (inserted false e b c) := by
  have hh := current_live hr hw hη hm e b c
  have ha := insert_probe e b c
  rw [feed,live_scale ha (turn_min hη),live_scale ha (turn_min hw.minimum),
    live,insert_zero hr hη hm e hb,sub_zero] at hh
  exact (le_of_mul_le_mul_left hh (pow_pos hr.pos 2)).trans (live_le (turn_min hw.minimum) ha.patch)

theorem current_sum_size (t K μ : ℝ) (ω : State) (e : Bool) (a : ℝ) :
    4 * size t K μ ω (inserted false e (a/2) (a/2)) +
      a^2 * size t K μ ω (diff false 0 (step e)) =
    2 * size t K μ ω (inserted false e a 0) + 2 * size t K μ ω (inserted false e 0 a) := by
  have he : inserted false e a 0 + inserted false e 0 a =
      (2:ℝ) • inserted false e (a/2) (a/2) := by unfold inserted; module
  have hd : inserted false e a 0 - inserted false e 0 a =
      (-a) • diff false 0 (step e) := by unfold inserted diff; module
  rw [← parallelogram,he,hd,size_scale,size_scale,neg_sq]
  norm_num

theorem field_step (hr : Region t (2*t) μ) (hn : μ ≠ 4*t)
    (hw : AlignedState t (2*t) μ ω) (hη : Minimizes t (2*t) μ η)
    (hm : transverse η = M t (2*t) μ) (e : Bool) :
    size t (2*t) μ (turnY ω) (diff false 0 (step e)) ≤
    size t (2*t) μ (turnY η) (diff false 0 (step e)) := by
  let l := larmor t μ
  have hl : l ≠ 0 := div_ne_zero (sub_ne_zero.mpr hn) (mul_ne_zero (by norm_num) hr.pos.ne')
  have hp := subtracted_size hr hw hη hm e (add_halves l)
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hl)
  linarith only [current_sum_size t (2*t) μ (turnY ω) e l,
    current_sum_size t (2*t) μ (turnY η) e l,left_size hr hw hη hm e l,
    right_size hr hw hη hm e l,hp]

end Iso

end XY.Square.Pulse
