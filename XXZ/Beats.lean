module

public import XXZ.Rectify

/-!
# Removing all nonconstant symmetric quadratic harmonics
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


def co (v : ℝ) (z : ℂ) := Complex.cos (v*z)
def si (v : ℝ) (z : ℂ) := Complex.sin (v*z)
def pri (v : ℝ) (z : ℂ) := si v z / v
def freq (v : ℝ) (z : ℂ) := if v = 0 then 0 else co v z

def EvenTone (P v : ℝ) := Real.cos (v*P) = 1 ∧ Real.sin (v*P) = 0

theorem co_real (v t : ℝ) : co v t = (Real.cos (v*t) : ℂ) := by simp [co]
theorem si_real (v t : ℝ) : si v t = (Real.sin (v*t) : ℂ) := by simp [si]

theorem co_der (v : ℝ) (z : ℂ) : HasDerivAt (co v) (-si v z * v) z := by
  simpa [si] using! (((hasDerivAt_id' z).const_mul (v:ℂ)).ccos)

theorem si_der (v : ℝ) (z : ℂ) : HasDerivAt (si v) (co v z * v) z := by
  simpa [co] using! (((hasDerivAt_id' z).const_mul (v:ℂ)).csin)

theorem pri_der (v : ℝ) (z : ℂ) : HasDerivAt (pri v) (freq v z) z := by
  unfold pri
  by_cases hv : v = 0
  · subst v
    simpa [freq] using hasDerivAt_const z (0:ℂ)
  simpa [freq,hv] using! (si_der v z).div_const (v:ℂ)

def firstMix (u v : ℝ) (z : ℂ) := -(pri (u-v) z + pri (u+v) z)/4
def lastMix (u v : ℝ) (z : ℂ) := -(pri (u-v) z - pri (u+v) z)/4
def firstMix' (u v : ℝ) (z : ℂ) := -(freq (u-v) z + freq (u+v) z)/4
def lastMix' (u v : ℝ) (z : ℂ) := -(freq (u-v) z - freq (u+v) z)/4

theorem first_der (u v : ℝ) (z : ℂ) : HasDerivAt (firstMix u v) (firstMix' u v z) z :=
  ((pri_der (u-v) z).add (pri_der (u+v) z)).neg.div_const _
theorem last_der (u v : ℝ) (z : ℂ) : HasDerivAt (lastMix u v) (lastMix' u v z) z :=
  ((pri_der (u-v) z).sub (pri_der (u+v) z)).neg.div_const _

def diag (u v : ℝ) : ℝ := if u = v then 1/4 else 0

theorem real_parts {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (t : ℝ) :
    firstMix' u v t = ((diag u v - 1/2*(Real.cos (u*t)*Real.cos (v*t)):ℝ):ℂ) ∧
    lastMix' u v t = ((diag u v - 1/2*(Real.sin (u*t)*Real.sin (v*t)):ℝ):ℂ) := by
  have hn : u+v ≠ 0 := by positivity
  have hh : freq (u-v) t = (Real.cos (u*t-v*t):ℂ) - 4*(diag u v:ℂ) := by
    unfold freq diag
    by_cases he : u = v
    · subst v; simp
    rw [ite_eq_right (sub_ne_zero.mpr he),ite_eq_right he,co_real,sub_mul]
    simp
  simp only [firstMix',lastMix',hh,show freq (u+v) t = co (u+v) t from ite_eq_right hn,
    co_real,add_mul,Real.cos_add,Real.cos_sub]
  push_cast
  constructor <;> ring

theorem mix_zero {u v P : ℝ} (hu : EvenTone P u) (hv : EvenTone P v) :
    firstMix u v P = 0 ∧ lastMix u v P = 0 := by
  simp [firstMix,lastMix,pri,si_real,sub_mul,add_mul,Real.sin_add,Real.sin_sub,hu.2,hv.2]

end XY.Square.Pulse
