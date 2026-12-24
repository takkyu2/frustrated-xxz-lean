module

public import XXZ.ExcessField

/-!
# Spectral separation and positivity for site-dependent sources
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

theorem Base.mode_zero (hg : Base t K μ f E ψ) :
    ∃ i, (gap_h t K μ f E).eigenvalues i = 0 := by
  let H := gap_h t K μ f E
  by_contra! hn
  have hu := hg.unit
  rw [mass_modes H] at hu
  have hh : ∃ i, 0 < ‖br (mode H i) ψ‖^2 := by
    by_contra! he
    have hh := sum_nonpos (s := univ) (fun i _ => he i)
    rw [hu] at hh
    norm_num at hh
  obtain ⟨i,hp⟩ := hh
  have he := cost_modes H ψ
  rw [hg.ev_zero,Complex.zero_re] at he
  exact he.not_lt (sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (hg.nonneg _))
    ⟨i,mem_univ i,mul_pos hp ((hg.nonneg _).lt_of_ne (hn i).symm)⟩)


theorem Base.pair_gap (hg : Base t K μ f E ψ) (ht : 0 ≤ t) (hk : |K| ≤ 2*t)
    (hh : 0 ≤ h) (hf : ∀ x, h ≤ f x) {i j : Config (Site L)} (hij : i ≠ j) :
    2*h ≤ (gap_h t K μ f E).eigenvalues i + (gap_h t K μ f E).eigenvalues j := by
  let A := gap_h t K μ f E
  obtain ⟨C,_,hb⟩ := decay_compare (Disk.testLeft A) (Disk.testRight A) i j μ E ht hk hh hf
  obtain ⟨w,hw⟩ := Disk.cold_corner A hg.nonneg
  apply Disk.exp_rates (C := C) hw
  intro β hβ
  rw [← Disk.cost_pair A β hij]
  exact hb β hβ

theorem Base.gap_mode (hg : Base t K μ f E ψ) (ht : 0 ≤ t)
    (hk : |K| ≤ 2*t) (hh : 0 ≤ h) (hf : ∀ x, h ≤ f x) :
    ∃ i, (gap_h t K μ f E).eigenvalues i = 0 ∧
      ∀ j, j ≠ i → 2*h ≤ (gap_h t K μ f E).eigenvalues j := by
  obtain ⟨i,hi⟩ := hg.mode_zero
  exact ⟨i,hi,fun j hj => by simpa only [hi,add_zero] using hg.pair_gap ht hk hh hf hj⟩

theorem Base.overlap (hg : Base t K μ f E ψ)
    (hh : 0 < h) {i : Config (Site L)}
    (hi : ∀ j, j ≠ i → 2*h ≤ (gap_h t K μ f E).eigenvalues j) (v : Wave (Site L)) :
    ‖br ψ v‖ = ‖br (mode (gap_h t K μ f E) i) v‖ := by
  let H := gap_h t K μ f E
  have hz (j) (hj : j ≠ i) : br (mode H j) ψ = 0 := by
    by_contra hn
    have he := cost_modes H ψ
    rw [hg.ev_zero,Complex.zero_re] at he
    exact he.not_lt (sum_pos' (fun k _ => mul_nonneg (sq_nonneg _) (hg.nonneg k))
      ⟨j,mem_univ j,mul_pos (by positivity) (lt_of_lt_of_le (by positivity) (hi j hj))⟩)
  have hu := hg.unit
  rw [mass_modes H,sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => by simp [hz j hj])] at hu
  have hn : ‖br (mode H i) ψ‖ = 1 := by nlinarith [norm_nonneg (br (mode H i) ψ)]
  rw [br_modes H,sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => by simp [hz j hj]),
    norm_mul,RCLike.norm_conj,hn,one_mul]

theorem Base.separation (hg : Base t K μ f E ψ) (ht : 0 ≤ t)
    (hk : |K| ≤ 2*t) (hh : 0 < h) (hf : ∀ x, h ≤ f x) (v : Wave (Site L)) :
    2*h*(mass v - ‖br ψ v‖^2) ≤ (ev v (gap t K μ f E)).re := by
  let H := gap_h t K μ f E
  obtain ⟨i,hi,hj⟩ := hg.gap_mode ht hk hh.le hf
  rw [mass_modes H,cost_modes H,hg.overlap hh hj v,
    ← add_sum_erase _ _ (mem_univ i),add_sub_cancel_left,mul_sum,
    ← add_sum_erase univ (fun j => ‖br (mode H j) v‖^2 * H.eigenvalues j) (mem_univ i)]
  rw [show H.eigenvalues i = 0 from hi,mul_zero,zero_add]
  apply sum_le_sum
  intro j hj'
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hj j (mem_erase.mp hj').1) (sq_nonneg _)


theorem fixed (t K μ : ℝ) (f : Site L → ℝ) (E : ℝ) : Fixed (gap t K μ f E) := by
  rw [split t K μ 0]
  apply (fixed_gap ..).sub
  exact Fixed.sum _ fun _ _ => ((fixed_ladder ..).add (fixed_ladder ..)).smul (by simp)

theorem Base.flow (hg : Base t K μ f E φ) (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hs : 0 ≤ s) :
    Flow φ (kernel (gap t K μ f E) s) :=
  ⟨good ht hk μ E f hs,(fixed ..).kernel _,kernel_symm (gap_h ..) _,
    kernel_fixes hg.zero _,kernel_small (gap_h ..) hg.nonneg hs⟩

theorem Base.law (hg : Base t K μ f E φ) (ht : 0 ≤ t) (hk : |K| ≤ 2*t)
    (hh : 0 < h) (hf : ∀ x, h ≤ f x) : Upper.Law φ := by
  obtain ⟨i,h₀,hi⟩ := hg.gap_mode ht hk hh.le hf
  have hr := trace_limit (gap_h t K μ f E) hg.unit hg.zero h₀
    (fun j hj => lt_of_lt_of_le (by positivity) (hi j hj))
  refine ⟨hg.unit,?_⟩
  intro n P hP y z hz
  refine le_of_tendsto_of_tendsto (hr (P y)).norm ((hr (P z)).norm.const_mul _) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with β hb
  exact (hP.left (good ht hk μ E f hb)).bound y hz

end XY.Square.Profile
