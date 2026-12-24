module

public import XXZ.Winding

/-!
# Twisted variational inequality at a real parameter in the Cayley chart
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


open Switch
variable {L : ℕ} {m : Table (Site L)} {z : ℂ} {t K : ℝ}

theorem wind_total (hu : Uniform m) (hz : ‖z‖ = 1) (t K μ : ℝ) :
    total t K μ L (rotate (wind z) m) +
    (∑ x, 2*t*pair (rotate (wind z) m) x (next x)) =
    volume L * (densityEnergy t K μ (view m) + 2*t*G (view m)) := by
  have he (x) : pair m x x = pair m 0 0 := by simpa using hu.pair x 0
  simp only [total,XY.total,countPairs,Fintype.sum_bool,vertical hz,wind_diag hz,
    rotated_joint m (wind_unit hz),he,hu.pair,hu.joint,next]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  simp only [densityEnergy,pairs,rho,corr,G,view,pair,joint,volume,
    relabel_cons,relabel_nil,project_zero,Fintype.sum_bool]
  ring

theorem wind_bound (ht : 0 ≤ t) (hk : 0 ≤ K) (hL : Even (L+3))
    (hu : Uniform m) (hm : m ∈ ensembles (Site L)) (hz : ‖z‖ = 1) :
    bondFee t z (view m) ≤ densityEnergy t K (2*K) (view m) + boxPressure t K (2*K) L +
      2*t*G (view m) + 6*t/((L:ℝ)+3) := by
  have he := grad_bound ht hk hL (ensemble_rotate (wind_unit hz) hm)
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun x _ => wind_price ht hu hm hz x)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,Finset.sum_add_distrib,
    seam_sum] at hp
  have hl : 0 < (L:ℝ)+3 := by positivity
  have hb : volume L * (6*t/((L:ℝ)+3)) = ((L:ℝ)+3)*(6*t) := by
    rw [volume_eq]; field_simp
  change volume L * _ ≤ _ at hp
  apply le_of_mul_le_mul_left _ (volume_pos L)
  linarith only [hp,he,hb,wind_total hu hz t K (2*K)]

def cayley (r : ℝ) : ℂ := ⟨(1-r^2)/(1+r^2), -2*r/(1+r^2)⟩

theorem cayley_unit (r : ℝ) : ‖cayley r‖ = 1 := by
  have he : ‖cayley r‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [cayley]
    field_simp
    ring
  nlinarith [norm_nonneg (cayley r)]

def currentMean (t : ℝ) (ω : State) := -2*t*(horizontal ω).im

theorem cost_chart (t r : ℝ) (ω : State) :
    (1+r^2)*(bondFee t (cayley r) ω - 2*t*G ω) =
    2*t*r^2*‖amplitude ω‖^2 - 2*r*currentMean t ω - 4*t*r^2*G ω := by
  rw [bondFee,norm_mul,mul_pow,Complex.sq_norm,Complex.normSq_apply,Complex.sub_im,Complex.one_im,
    Complex.sub_re,Complex.one_re,Complex.mul_re,currentMean]
  simp only [cayley,horizontal,G]
  field_simp
  ring

def work (t K r : ℝ) (ω : State) :=
  (1+r^2)*(densityEnergy t K (2*K) ω + pressure t K (2*K)) +
  2*r*currentMean t ω + 4*t*r^2*G ω - 2*t*r^2*‖amplitude ω‖^2

theorem work_bound (ht : 0 ≤ t) (hk : 0 ≤ K) (hL : Even (L+3))
    (hu : Uniform m) (hm : m ∈ ensembles (Site L)) (r : ℝ) :
    (1+r^2)*(pressure t K (2*K) - boxPressure t K (2*K) L - 6*t/((L:ℝ)+3)) ≤
      work t K r (view m) := by
  have he := wind_bound ht hk hL hu hm (cayley_unit r)
  unfold work
  linarith only [cost_chart t r (view m),
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+r^2)]

end XY.Square.Dynamic
