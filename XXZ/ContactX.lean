module

public import XXZ.EvenOrbit

/-!
# Exact transverse contact identity for every real aligned state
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

theorem active_X (hr : Region t K μ) (hw : AlignedState t K μ ω) (i : Cell) :
    live t K μ (exciter true i) (turnY ω) = 1 := by
  rw [live,size_exciter (turn_min hw.minimum),
    (turn_silent hw hr.pos i).residue_eq (turn_min hw.minimum) (drive ..),sub_zero]

theorem transverse_size (hr : Region t K μ) (hw : AlignedState t K μ ω)
    (hη : Minimizes t K μ η) (hm : transverse η = M t K μ) (i j : Cell) :
    size t K μ (turnY ω) (diff true i j) = size t K μ (turnY η) (diff true i j) := by
  have hu := top_aligned hr hη hm
  have hs := (Spin.letter_pair i true).plus (Spin.letter_pair j true)
  have hd := (Spin.letter_pair i true).sub (Spin.letter_pair j true)
  have h1 := hs.compare_live (mate_drive i j) hr (turn_min hw.minimum) hη hm
  have h2 := hd.compare_live (diff_drive true i j) hr (turn_min hw.minimum) hη hm
  have he (θ) (h : AlignedState t K μ θ) :
      live t K μ (mate i j) (turnY θ) + live t K μ (diff true i j) (turnY θ) = 4 := by
    rw [mate,diff,live_para (turn_min h.minimum) (drive true i) (drive true j),
      active_X hr h,active_X hr h]
    norm_num
  have hh : live t K μ (diff true i j) (turnY ω) = live t K μ (diff true i j) (turnY η) := by
    unfold mate diff at *
    linarith only [h1,h2,he ω hw,he η hu]
  have hb (θ) (h : AlignedState t K μ θ) :
      live t K μ (diff true i j) (turnY θ) = size t K μ (turnY θ) (diff true i j) := by
    have hh := ((turn_silent h hr.pos i).sub (turn_silent h hr.pos j)).residue_eq
      (turn_min h.minimum) (diff_drive true i j)
    rw [live,show residue _ _ _ (diff true i j) _ = 0 from hh,sub_zero]
  rwa [hb ω hw,hb η hu] at hh

theorem transverse_contact (hr : Region t K μ) (hw : AlignedState t K μ ω)
    (hη : Minimizes t K μ η) (hm : transverse η = M t K μ) (i j : Cell) :
    dot t K μ (turnY ω) (exciter true i) (exciter true j) =
      dot t K μ (turnY η) (exciter true i) (exciter true j) := by
  have he (θ) (h : Minimizes t K μ θ) :
      size t K μ θ (diff true i j) = 2 - 2*dot t K μ θ (exciter true i) (exciter true j) := by
    have hh := dot_sym h (drive true i).patch (drive true j).patch
    have hx := size_exciter h true i
    have hy := size_exciter h true j
    unfold size at *
    rw [diff,dot_sub,dot_diff,dot_diff]
    linarith only [hh,hx,hy]
  have hu := transverse_size hr hw hη hm i j
  rw [he _ (turn_min hw.minimum),he _ (turn_min hη)] at hu
  linarith only [hu]


end Iso

end XY.Square.Pulse
