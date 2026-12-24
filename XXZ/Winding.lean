module

public import XXZ.GaugeBound

/-!
# A linear phase on the torus with a controlled wrap-around bond
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


open Switch

variable {L : ℕ} {m : Table (Site L)} {z : ℂ} {t K : ℝ}

def wind (z : ℂ) (x : Site L) := z^x.1.val
def view (m : Table (Site L)) : State := fun w => m (relabel (project L) w)
def horizontal (ω : State) := corr ω 0 (step false)

theorem wind_unit (hz : ‖z‖ = 1) (x : Site L) : ‖wind z x‖ = 1 := by
  rw [wind,norm_pow,hz,one_pow]

theorem wind_step (z : ℂ) (x : Site L) (h : ¬ seam L x false) :
    wind z (next x) = wind z x * z := by
  have he : x.1 ≠ last L := h
  simp [wind,next,project,step,next_val _ he,pow_succ]

theorem vertical (hz : ‖z‖ = 1) (m : Table (Site L)) (x : Site L) :
    pair (rotate (wind z) m) x (x + project L (step true)) =
      pair m x (x + project L (step true)) := by
  have he : wind z (x + project L (step true)) = wind z x := by simp [wind,project,step]
  rw [rotated_pair,he,mul_comm (conj _),unit_mul_conj (wind_unit hz x),one_mul]
  rfl

theorem wind_diag (hz : ‖z‖ = 1) (m : Table (Site L)) (x : Site L) :
    pair (rotate (wind z) m) x x = pair m x x := by
  rw [rotated_pair,mul_comm (conj _),unit_mul_conj (wind_unit hz x),one_mul]
  rfl

theorem uniform_amp (hu : Uniform m) (x : Site L) :
    m [(x,false)] = amplitude (view m) := by
  simpa [view,amplitude] using hu.shift x [(0,false)]

theorem uniform_hop (hu : Uniform m) (x : Site L) :
    m [(x,true),(next x,false)] = horizontal (view m) := by
  simpa [next,view,horizontal,corr] using hu.shift x [(0,true),(project L (step false),false)]

theorem wind_hop (hu : Uniform m) (hz : ‖z‖ = 1) (x : Site L) (h : ¬ seam L x false) :
    pair (rotate (wind z) m) x (next x) = (z * horizontal (view m)).re := by
  rw [rotated_pair,wind_step z x h,uniform_hop hu,← mul_assoc,mul_comm (conj _),
    unit_mul_conj (wind_unit hz x),one_mul]

theorem wind_grad (hu : Uniform m) (hz : ‖z‖ = 1) (x : Site L) (h : ¬ seam L x false) :
    ‖grad (rotate (wind z) m) x‖ = ‖(1-z)*amplitude (view m)‖ := by
  have he : grad (rotate (wind z) m) x = wind z x * ((1-z)*amplitude (view m)) := by
    simp [grad,rotate,wordPhase,uniform_amp hu,wind_step z x h]
    ring
  rw [he,norm_mul,wind_unit hz,one_mul]

def bondFee (t : ℝ) (z : ℂ) (ω : State) :=
  t/2*‖(1-z)*amplitude ω‖^2 + 2*t*(z*horizontal ω).re

theorem wind_price (ht : 0 ≤ t) (hu : Uniform m) (hm : m ∈ ensembles (Site L)) (hz : ‖z‖ = 1)
    (x : Site L) :
    bondFee t z (view m) ≤ t/2*‖grad (rotate (wind z) m) x‖^2 +
      2*t*pair (rotate (wind z) m) x (next x) + if seam L x false then 6*t else 0 := by
  unfold bondFee
  split
  · have ha : ‖(1-z)*amplitude (view m)‖ ≤ 2 := by
      rw [norm_mul,← uniform_amp hu x]
      refine (mul_le_of_le_one_right (norm_nonneg _) (ensemble_bound hm _)).trans ?_
      exact (norm_sub_le _ _).trans (by rw [norm_one,hz]; norm_num)
    have hb : (z*horizontal (view m)).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul,hz,one_mul,← uniform_hop hu x]
      exact ensemble_bound hm _
    have hc : -1 ≤ pair (rotate (wind z) m) x (next x) :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans
        (ensemble_bound (ensemble_rotate (wind_unit hz) hm) [(x,true),(next x,false)]))).1
    have he := pow_le_pow_left₀ (norm_nonneg _) ha 2
    linarith only [mul_le_mul_of_nonneg_left he ht,mul_le_mul_of_nonneg_left hb ht,
      mul_le_mul_of_nonneg_left hc ht,mul_nonneg ht (sq_nonneg ‖grad (rotate (wind z) m) x‖)]
  · rename_i h
    rw [wind_grad hu hz x h,wind_hop hu hz x h,add_zero]

end XY.Square.Dynamic
