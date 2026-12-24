module

public import J1J2.Harmonic

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Harmonic

open Sharp Moment

variable {L : ℕ} {x y u v : ℝ} {d : Cell}

theorem basis_tone (n : ℕ) (p : Site L) (d : Cell) :
    basis n (toneCos p d) = toneCos p (n • d) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [basis,toneCos]
  | one => simp [basis]
  | more n h k =>
    rw [basis,k,h]
    have ha := cos_mul p (project L ((n+1) • d)) (project L d)
    rw [← project_sub,← project_add,show (n+1) • d - d = n • d by simp [add_smul],
      show (n+1) • d + d = (n+2) • d by rw [succ_nsmul _ (n+1)]] at ha
    unfold toneCos
    linarith only [ha]

theorem wave_tone (i : ℤ) (p : Site L) (d : Cell) :
    wave i (toneCos p d) = toneCos p (i • d) := by
  rw [wave,basis_tone,← natCast_zsmul,Int.natCast_natAbs]
  rcases le_total 0 i with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,neg_smul,toneCos,toneCos,
    show project L (-(i • d)) = -project L (i • d) by simp [project],tone_neg,Complex.conj_re]

def mean (f : Cell → ℝ) (d : Cell) :=
  (f d + f (d.1,-d.2) + f (d.2,d.1) + f (d.2,-d.1))/4

theorem split_cell (i j : ℤ) :
    i • step false + j • step true = (i,j) ∧
    i • step false - j • step true = (i,-j) := by
  constructor <;> ext <;> simp [step]

theorem wave_xy (i j : ℤ) (p : Site L) :
    wave i (cosP p false)*wave j (cosP p true) =
    (toneCos p (i,-j) + toneCos p (i,j))/2 := by
  change wave i (toneCos p (step false))*wave j (toneCos p (step true)) = _
  rw [wave_tone,wave_tone,toneCos,toneCos,cos_mul,← project_sub,← project_add,
    (split_cell _ _).1,(split_cell _ _).2]
  rfl

theorem signal_tone (d : Cell) (p : Site L) :
    signal d (gamma p) (nu p) = mean (toneCos p) d := by
  rw [gamma,nu,signal_eq,group,wave_xy,wave_xy,mean]
  ring

theorem signal_bound (d : Cell) (p : Site L) : |signal d (gamma p) (nu p)| ≤ 1 := by
  have he (x : Cell) : -1 ≤ toneCos p x ∧ toneCos p x ≤ 1 := by
    rw [← abs_le,toneCos]
    exact (Complex.abs_re_le_norm _).trans (norm_tone _ _).le
  rw [signal_tone,mean,abs_le]
  constructor <;> linarith only [he d,he (d.1,-d.2),he (d.2,d.1),he (d.2,-d.1)]

end TorusFee.Harmonic
end FrustratedXXZ
