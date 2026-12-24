module

public import XXZ.XCompare

/-!
# Integrated response to arbitrary signed changes in the field
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Profile

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {L : ℕ}
variable {t K μ E β h r s : ℝ} {f g u : Site L → ℝ}
variable {φ ψ : Wave (Site L)}


open Upper

def Area (g : ℝ → ℝ) (a : ℝ) : Prop :=
  Continuous g ∧ Tendsto (fun R : ℝ => ∫ s in (0:ℝ)..R, g s) atTop (𝓝 a)

variable {ι : Type} [Fintype ι] {F G : ℝ → ℝ} {a b : ℝ}

theorem area_series (c d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (he : ∀ s, F s = ∑ i, c i * d i * Real.exp (-s * d i)) : Area F (∑ i, c i) := by
  rw [funext he]
  exact ⟨by fun_prop,integrated hd⟩

theorem Area.scale (hg : Area G a) (r : ℝ) :
    Area (fun s => r * G s) (r*a) := by
  refine ⟨continuous_const.mul hg.1,?_⟩
  simp only [intervalIntegral.integral_const_mul]
  exact hg.2.const_mul r

theorem area_sum {F : ι → ℝ → ℝ} {a : ι → ℝ} (hf : ∀ i, Area (F i) (a i)) :
    Area (fun s => ∑ i, F i s) (∑ i, a i) := by
  refine ⟨continuous_finsetSum _ fun i _ => (hf i).1,?_⟩
  simp_rw [intervalIntegral.integral_finsetSum (fun i _ => (hf i).1.intervalIntegrable _ _)]
  exact tendsto_finsetSum _ fun i _ => (hf i).2

theorem Area.mono (hf : Area F a) (hg : Area G b) (he : ∀ s, 0 ≤ s → F s ≤ G s) :
    a ≤ b := by
  refine le_of_tendsto_of_tendsto hf.2 hg.2 ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  exact intervalIntegral.integral_mono_on hR (hf.1.intervalIntegrable _ _)
    (hg.1.intervalIntegrable _ _) (fun s hs => he s hs.1)

def susc {A : Op X} (ha : A.IsHermitian) (v : Wave X) : ℝ :=
  ∑ i, ‖br (mode ha i) v‖^2 / ha.eigenvalues i

theorem Base.area (hg : Base t K μ f E φ) (ht : 0 ≤ t) (hk : |K| ≤ 2*t)
    (hh : 0 < h) (hf : ∀ i, h ≤ f i) {V : Op (Site L)} (hv : V.IsHermitian) :
    Area (fun s => -(cov φ (kernel (gap t K μ f E) s) V V).re)
      (susc (gap_h t K μ f E) (V *ᵥ φ)) := by
  let H := gap_h t K μ f E
  let v := V *ᵥ φ
  obtain ⟨i,hz,hi⟩ := hg.gap_mode ht hk hh.le hf
  have h0 : H.eigenvalues i = 0 := hz
  let d := fun j => if j = i then 1 else H.eigenvalues j
  have hp (j) : 0 < d j := by
    unfold d
    split
    · exact one_pos
    · exact lt_of_lt_of_le (by positivity) (hi _ ‹_›)
  apply area_series (fun j => ‖br (mode H j) v‖^2 / H.eigenvalues j) d hp
  intro s
  have h1 : (ev φ V * ev φ V).re = ‖br (mode H i) v‖^2 := by
    rw [← hg.overlap hh hi]
    unfold v
    rw [br_ev,ev_real hv φ,Complex.norm_real,Real.norm_eq_abs,sq_abs,← Complex.ofReal_mul,
      Complex.ofReal_re,sq]
  have h2 (T : Op (Site L)) : ev φ (V * T * V) = ev v T := by
    unfold v
    rw [← br_ev,← br_ev,br_adj,hv.eq,mulVec_mulVec,mulVec_mulVec,mul_assoc]
  simp only [cov,Complex.sub_re,h1,h2,kernel_ev H,neg_sub]
  rw [← add_sum_erase _ _ (mem_univ i),h0,mul_zero,Real.exp_zero,mul_one,add_sub_cancel_left]
  rw [← add_sum_erase univ (fun j => ‖br (mode H j) v‖^2 / H.eigenvalues j * d j *
    Real.exp (-s*d j)) (mem_univ i),h0,div_zero,zero_mul,zero_mul,zero_add]
  apply sum_congr rfl
  intro j hj
  have hd : d j = H.eigenvalues j := ite_eq_right (mem_erase.mp hj).1
  rw [hd,div_mul_cancel₀ _ ((hp j).ne'.symm.trans_eq hd).symm]

theorem Base.susc_le (hg : Base t K μ f E φ) (ht : 0 ≤ t) (hk : |K| ≤ 2*t)
    (hh : 0 < h) (hf : ∀ i, h ≤ f i) (hr : Plain φ) (u : Site L → ℝ) :
    h * susc (gap_h t K μ f E) (field u *ᵥ φ) ≤ ∑ i, (u i)^2 := by
  have ha (i) : Area (fun s => ∑ j, f j * corrY φ (kernel (gap t K μ f E) s) i j)
      (ev φ (ladder i false)).re := by
    obtain ⟨c,d,hd,hc,he⟩ := hg.ward ht hk hh hf hr i
    rw [← hc]
    exact area_series c d hd he
  have ha' := area_sum fun i => (ha i).scale ((u i)^2)
  refine (((hg.area ht hk hh hf (field_h u)).scale h).mono ha' (fun s hs =>
    bound_field (hg.law ht hk hh hf) hr (hg.flow ht hk hs) hh hf u)).trans ?_
  refine sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _) ((Complex.re_le_norm _).trans ?_)
  simpa [pureMoments,hg.unit] using moment_bound [(i,false)] φ

end XY.Square.Profile
