module

public import XXZ.CurrentRule

/-!
# The mass comparison for centered transverse combinations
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

theorem Spin.compare_skew (hs : Spin A B) (ha : Drive false A) (hr : Region t K μ)
    (hw : Minimizes t K μ ω) (hη : Minimizes t K μ η) (hm : transverse η = M t K μ)
    (hf : Bank f) : readBank t K μ A f (turnY η) ≤ readBank t K μ A f ω := by
  have hp : Score t K μ (fun u => (-1:ℝ) * readBank t K μ A f u) := ha.bank t K μ hf
  have hh : Midpoint t K μ (fun u => (-1:ℝ) * readBank t K μ A f u) := by
    intro u y z hu hy hz he
    dsimp only
    rw [bank_mid (of_drive ha) hf _ _ _ hu hy hz he]
    ring
  have hc := (hs.bank (of_drive ha) (top_aligned hr hη hm) hf).scale (-1)
  have he := (from_score hr hp hh).compare hr hη hm (hc.control hr hη hm) hw
  simpa using he

theorem Spin.turned_size (hs : Spin A B) (hw : AlignedState t K μ ω) :
    size t K μ (turnY ω) A = size t K μ ω B := by
  rw [size_full,size_full,hs.quarter hw]

theorem Spin.compare_centered (hs : Spin A B) (hu : Spin B A) (ha : Drive false A)
    (hr : Region t K μ) (hw : AlignedState t K μ ω)
    (hη : Minimizes t K μ η) (hm : transverse η = M t K μ)
    (hz : measureAt t K μ η B = 0) : size t K μ η B ≤ size t K μ ω B := by
  have he : Silent t K μ (turnY η) A := by
    apply Silent.from_phase (turn_min hη) Complex.norm_I (A := B)
    · have hh : phase Complex.I (turnY η) = η := by
        simpa [turnY,phase] using rotate_inv (fun _ : Cell => -Complex.I) (fun _ => by simp) η
      rw [hh]
      exact centered_silent hr hη hm hu.first hz
    simpa using hu.move Complex.I Complex.norm_I
  have hh : live t K μ A (turnY η) ≤ live t K μ A (turnY ω) :=
    le_of_tendsto_of_tendsto (read_limit ha.patch (turn_min hη))
      (read_limit ha.patch (turn_min hw.minimum)) (Eventually.of_forall fun _ =>
        hs.compare_skew ha hr (turn_min hw.minimum) hη hm (high_bank _))
  have hx := hh.trans (live_le (turn_min hw.minimum) ha.patch)
  rwa [live,he.residue_eq (turn_min hη) ha,sub_zero,
    hs.turned_size (top_aligned hr hη hm),hs.turned_size hw] at hx

theorem spin_diff (d : Bool) (i j : Cell) : Spin (diff d i j) (diff (!d) i j) :=
  (Spin.letter_pair i d).sub (Spin.letter_pair j d)

theorem lower_mass (hr : Region t K μ) (hw : AlignedState t K μ ω)
    (hη : Minimizes t K μ η) (hm : transverse η = M t K μ) (i j : Cell) :
    size t K μ η (diff true i j) ≤ size t K μ ω (diff true i j) := by
  apply (spin_diff false i j).compare_centered (spin_diff true i j)
    (diff_drive false i j) hr hw hη hm
  simp only [Bool.not_false,diff,map_sub,read_x hη,sub_self]

theorem lower_bend (hr : Region t K μ) (hw : AlignedState t K μ ω)
    (hη : Minimizes t K μ η) (hm : transverse η = M t K μ) (i j k : Cell) :
    size t K μ η (diff true i j - diff true j k) ≤
      size t K μ ω (diff true i j - diff true j k) := by
  apply ((spin_diff false i j).sub (spin_diff false j k)).compare_centered
    ((spin_diff true i j).sub (spin_diff true j k))
    ((diff_drive false i j).sub (diff_drive false j k)) hr hw hη hm
  simp only [Bool.not_false,diff,map_sub,read_x hη,sub_self]

end Iso

end XY.Square.Pulse
