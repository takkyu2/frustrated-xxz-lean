module

public import J1J2.CuspDrift

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace CuspBound

open Cusp Time Expansion Selection Pulse.Iso Neel
open scoped ComplexOrder

variable {η : State} {i j k : Cell} {b d : Bool} {y z : ℝ}
variable {s : Series (1/2) 1 (2*1) η}

theorem one_mask (hs : ∀ n, PureField (s.p n)) (hy : 0 ≤ y)
    (i j : Cell) (b d : Bool) :
    y * ((1/2) * (η (mask j d ++ duo (j+step b) i d)).re) ≤
      (η (duo j i d)).re + 1259712*y*y := by
  obtain ⟨P,hp,hm⟩ := Time.orbit hs zone
  let F := P (mask j d)
  let v := duo j i d
  have ht := (Time.eqn hp (mask j d)).taylor
    (field_within _ _ _ (h:=0) ⟨le_rfl,zero_le_one⟩) (B_pos ..) v le_rfl hy
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hy,cost_eq] at ht
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans ht)).1
  rw [Complex.sub_re,Complex.sub_re,Complex.smul_re,smul_eq_mul] at h
  have he : P (mask j d) 0 = fun w => η (mask j d ++ w) := funext (hp.1 _)
  have hd := mul_le_mul_of_nonneg_left (drift s i j b d) hy
  rw [← he] at hd
  exact hd.trans (by linarith only [h,(sandwich hs hm j d v hy).2,
    (sandwich hs hm j d v (y:=0) le_rfl).1])

theorem flip (s : Series (1/2) 1 (2*1) η) (hl : Local η) (hn : i ≠ j) (hm : j ≠ k) :
    (η (mask j true ++ duo k i false)).re = (η (mask j true ++ duo k i true)).re := by
  have ha := hl.valid.conj (mask j true ++ duo k i true)
  rw [hl.valid.swap (by simp [sites,mask,duo,hm,hn.symm]),Cusp.same s]
  change (η (duo i k false ++ mask j true)).re = _
  have he : conj (η (mask j true ++ duo k i true)) = η (duo i k false ++ mask j true) := ha.symm
  rw [← he,Complex.conj_re]

theorem pair_drift (hs : ∀ n, PureField (s.p n)) (hl : Local η) (hn : i ≠ j)
    (hy : 0 ≤ y) (b : Bool) :
    y * (η (duo (j+step b) i false)).re ≤
      4*(η (duo j i false)).re + 5038848*y*y := by
  have hm : j ≠ j + step b := by simpa using (step_ne b).symm
  have ht := one_mask hs hy i j b true
  have hf := one_mask hs hy i j b false
  have ha : (η (duo j i true)).re = (η (duo j i false)).re := by
    simpa using congrArg Complex.re (Cusp.adjoint hl hn false)
  rw [ha] at ht
  rw [← Cusp.complement s j false,Complex.add_re,Bool.not_false,flip s hl hn hm]
  linarith only [ht,hf]

/-- The constant is obtained by using time y equal to the new matrix
element divided by twice the coefficient of y². -/
theorem adjacent (hs : ∀ n, PureField (s.p n)) (hl : Local η) (hn : i ≠ j)
    (b : Bool) :
    (η (duo (j+step b) i false)).re ^ 2 / 80621568 ≤ (η (duo j i false)).re := by
  have hp := (Complex.nonneg_iff.mp (word_pos s (duo (j+step b) i false))).1
  have hf := pair_drift hs hl hn (div_nonneg hp (by norm_num : (0:ℝ) ≤ 10077696)) b
  linarith only [hf]

end CuspBound
end FrustratedXXZ
