module

public import J1J2.HarmonicShift

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Harmonic

open Sharp Moment

variable {L : ℕ} {x y u v : ℝ} {d : Cell}

variable {I R : Type} [Fintype I] [Fintype R]

variable {F G : ℝ → ℝ → ℝ} {a b : Cell → ℝ}

def lap (f : Cell → ℝ) (d : Cell) := f d - 2*hop f d + diag f d
def tiltX (f : Cell → ℝ) (d : Cell) := f d - hop f d
def tiltY (f : Cell → ℝ) (d : Cell) := f d - diag f d

theorem Integrated.combo (h : Integrated F a) (k : Integrated G b) (r : ℝ) :
    Integrated (fun x y => F x y+r*G x y) (fun d => a d+r*b d) := by
  intro d
  apply ((h d).add ((k d).scale r)).congr
  · intro u v
    dsimp only [takeGrid]
    ring
  rfl

theorem Integrated.congr (h : Integrated F a) (hf : ∀ x y, F x y = G x y) (ha : ∀ d, a d = b d) :
    Integrated G b := (funext (fun x => funext (hf x)) : F = G) ▸
      (show a = b from funext ha) ▸ h

theorem Integrated.tiltX (h : Integrated F a) :
    Integrated (fun x y => F x y*(1-x)) (Harmonic.tiltX a) :=
  (h.combo h.hop (-1)).congr (by intros; ring) (by intro; unfold Harmonic.tiltX; ring)

theorem Integrated.tiltY (h : Integrated F a) :
    Integrated (fun x y => F x y*(1-y)) (Harmonic.tiltY a) :=
  (h.combo h.diag (-1)).congr (by intros; ring) (by intro; unfold Harmonic.tiltY; ring)

theorem lap_value : Integrated (fun x y => 1-2*x+y) (lap cost) :=
  ((unity.combo unity.hop (-2)).combo unity.diag 1).congr (by intros; ring)
    (by intro; unfold lap; ring)

theorem sum_values {H : I → ℝ → ℝ → ℝ} {k : I → ℝ} (h : ∀ i, Sums (H i) (k i)) :
    Sums (fun u v => ∑ i, H i u v) (∑ i, k i) := by
  choose w hw ha using h
  refine ⟨fun n => ∑ i, w i n, tendsto_finsetSum _ (fun i _ => hw i),fun n => ?_⟩
  apply Tendsto.congr _ (tendsto_finsetSum (s:=univ) (fun i _ =>
    (show Tendsto _ _ _ from ha i n)))
  intro L
  simp only [grid,← sum_div,Finset.sum_mul]
  exact congrArg (· / volume L) sum_comm

def charge (loc : I → Cell) (v w : R → I → ℝ) (f : Cell → ℝ) :=
  ∑ k : R × I × I, amplitude v w k * f (displacement loc k)

theorem Integrated.panel (h : Integrated F a) (loc : I → Cell) (v w : R → I → ℝ) :
    Sums (takeGrid (fun x y => Harmonic.panel loc v w x y * F x y)) (charge loc v w a) := by
  rw [panel_eq]
  apply (sum_values (fun k : R × I × I => (h (displacement loc k)).scale
    (amplitude v w k))).congr
  · intro u v
    dsimp only [takeGrid,packet]
    simp only [Finset.sum_mul,mul_assoc]
  rfl

theorem account (loc : I → Cell) (v w s : R → I → ℝ) :
    Ledger (panel loc v v) (panel loc w w) (panel loc w s) (panel loc s s)
      (charge loc v v cost) (charge loc v v (hop cost)) (charge loc v v (diag cost))
      (charge loc w w cost)
      (2*charge loc w s (lap cost)-charge loc s s (tiltX (lap cost)))
      (charge loc s s (tiltY (lap cost))) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [mul_one] using unity.panel loc v v
  · simpa only [one_mul] using unity.hop.panel loc v v
  · simpa only [one_mul] using unity.diag.panel loc v v
  · simpa only [mul_one] using unity.panel loc w w
  · apply (((lap_value.panel loc w s).scale 2).add
      ((lap_value.tiltX.panel loc s s).scale (-1))).congr
    · intro u z
      unfold takeGrid rebate
      ring
    ring
  apply (lap_value.tiltY.panel loc s s).congr
  · intro u z
    unfold takeGrid quadratic
    ring
  rfl

end TorusFee.Harmonic
end FrustratedXXZ
