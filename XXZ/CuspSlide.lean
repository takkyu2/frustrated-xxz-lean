module

public import XXZ.CuspStrict
public import XXZ.CornerRule
public import XXZ.StripRotate
public import XXZ.TiltBonds

/-!
# A unit translation exchanges the two tilts of an oriented extremal state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset CellOrder Neel Pulse.Axis

variable {t K μ a b p q : ℝ} {L : ℕ} {ω η ξ : State}
  {x y : Cell} {z : ℂ}

theorem back (ω : State) (x : Cell) : slide plane (slide plane ω x) (-x) = ω := by
  funext w
  change ω (plane.word x (plane.word (-x) w)) = _
  rw [plane.comp,add_neg_cancel]
  simp [Shifts.word,plane,relabel]

theorem slide_point (hw : Point t 1 ω) (x : Cell) : Point t 1 (slide plane ω x) := by
  refine ⟨shift_min hw.min x,?_⟩
  intro u hu v hv h
  have he : Mid (slide plane (slide plane ω x) (-x)) (slide plane u (-x))
      (slide plane v (-x)) := fun w => h (plane.word (-x) w)
  rw [back] at he
  have hh := congrArg (fun s => slide plane s (- -x))
    (hw.2 _ (shift_min hu (-x)) _ (shift_min hv (-x)) he)
  simpa only [back] using hh

theorem slide_mean (hw : Repeats 1 ω) (x : Cell) :
    cellMean 1 (slide plane ω x) = cellMean 1 ω := by
  funext u
  rw [mean_word,mean_word,← block_translate (fun j => atPos ω u (liftSite 1 j)) (project 1 x)]
  apply congrArg (block 1)
  funext j
  change ω (plane.word x (plane.word (liftSite 1 j) u)) = _
  rw [plane.comp,add_comm]
  exact period hw u (by rw [project_add,lifted,lifted])

theorem swap_z (ht : 0 < t) (hw : Point t 1 ω) :
    sz (slide plane ω (step false)) 0 = -sz ω 0 := by
  rw [← vertical_constant ht (by decide) hw (step false)]
  simp [sz,corr,slide,Shifts.word,plane,relabel]

theorem swap_x (ht : 0 < t) (hw : Point t 1 ω) :
    amplitude (slide plane ω (step false)) = amplitude ω := by
  simpa only [slide,Shifts.word,plane,relabel,List.map_cons,List.map_nil,add_zero,amplitude]
    using hw.constant_b ht (by positivity) (step false)

end XY.Square.Cusp
