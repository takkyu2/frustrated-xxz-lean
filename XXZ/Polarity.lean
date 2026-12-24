module

public import XXZ.Fitted

/-!
# Opposite signs for the cosine and the skew sine response
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

open Polynomial Spectral

variable {G A : BulkOp} {w : Observer} {ν : ℝ} {p q : P}

theorem br_zero (A : BulkOp) : bracket A 0 = 0 := map_zero (comm A)

theorem cos_pair (hw : Passive G w) (ha : LocalSum A) (hx : star A = A) (p q : P) :
    w (bracket (applyP G p A) (comm G (applyP G q A))) =
      -(2*lines G w A (p*q)) := by
  rw [swap,map_neg,mul_comm p q,hw.form_pair ha,applyP_star hw.self,hx]
  ring

theorem sin_pair (hw : Passive G w) (ha : LocalSum A) (hy : star A = -A) (p q : P) :
    w (bracket (comm G (applyP G p A)) (applyP G q A)) =
      -(2*lines G w A (p*q)) := by
  rw [hw.form_pair ha,applyP_star hw.self,hy,applyP_neg,
    show bracket (comm G (applyP G p A)) (-applyP G q A) = _ from
      map_neg (comm (comm G (applyP G p A))) _,map_neg]
  change w (bracket _ _) = -(2*(-w (bracket _ _)/2))
  ring

theorem cos_boost (hw : Passive G w) (ha : LocalSum A) (hx : star A = A)
    (hv : 0 < ν) (p : P) :
    w (cosine G A ν p).boost = (Spectral.value (lines G w A) (ν^2) p +
      lines G w A (remainder (ν^2) p ^ 2)/ν^2)/2 := by
  have he : w (bracket (comm G (applyP G p A)) A) = 2*lines G w A p := by
    rw [lines_eq,hx]; ring
  simp only [Tone.boost,Tone.weight,cosine,zero_add,br_sub,br_scale,br_scale',
    map_smul,smul_eq_mul,map_add,map_sub,cos_pair hw ha hx,he]
  rw [value_remainder,mul_add p,mul_one,map_add,sq (remainder _ _)]
  field_simp
  ring

theorem sin_boost (hw : Passive G w) (ha : LocalSum A) (hy : star A = -A)
    (ν : ℝ) (p : P) :
    w (sine G A ν p).boost = -Spectral.value (lines G w A) (ν^2) p/2 := by
  have he : A + applyP G (remainder (ν^2) p) A = applyP G (1+remainder (ν^2) p) A := by
    rw [applyP_add,applyP_one]
  simp only [Tone.boost,Tone.weight,sine,br_zero,zero_add,he,map_smul,smul_eq_mul,
    sin_pair hw ha hy,value_remainder]
  ring

end XY.Square.Pulse
