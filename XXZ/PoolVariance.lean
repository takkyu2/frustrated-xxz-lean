module

public import XXZ.Splits

/-!
# Concentration on all fixed words and selection of a single varying-density component
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion
variable {L : ℕ} {t K μ D : ℝ} {b : Bool} {ω η ξ : State}
  {m : (L : ℕ) → Table (Site L)} {f : ℕ → ℕ}

variable {P : ∀ L, Pool L}

theorem pool_var (hw : Extremal t K μ ω)
    (hm : Tendsto (fun L => image (P L).mix) atTop (𝓝 ω))
    (w : Word Cell) (F : ℂ →L[ℝ] ℝ) (hf : ∀ z, |F z| ≤ ‖z‖) :
    Tendsto (fun L => ∑ i, (P L).p i * (F (image ((P L).m i) w) - F (ω w))^2)
      atTop (𝓝 0) := by
  let a (L) (i) := F (image ((P L).m i) w)
  have ha (L) (i) : |a L i| ≤ 1 :=
    (hf _).trans ((mem_bounded.mp (image_bounded ((P L).mem i))) w)
  let Q := fun L => (P L).tilt (a L) (ha L)
  let R := fun L => (P L).tilt (-a L) (by simpa using ha L)
  have hh : Tendsto (fun L => image (Q L).mix) atTop (𝓝 ω) :=
    image_limit (m := fun L => (Q L).mix) (n := fun L => (R L).mix) hw
      (fun _ => Pool.closed _) (fun _ => Pool.closed _) hm (fun L => Pool.mid (a L) (ha L))
  have hk := F.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hh w)
  have hj := F.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hm w)
  have hl := ((hk.const_mul 2).sub (hj.const_mul 2)).add ((hj.sub_const (F (ω w))).pow 2)
  rw [sub_self,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at hl
  refine hl.congr fun L => ?_
  simp only [Function.comp_apply,Pool.image_mix,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,
    smul_eq_mul]
  exact ((P L).variance (a L) (F (ω w))).symm

def scatter (P : Pool L) (ω : State) (s : Finset (Word Cell)) (i : P.ι) :=
  ∑ w ∈ s, ‖image (P.m i) w - ω w‖^2

theorem pool_concentrates (hw : Extremal t K μ ω)
    (hm : Tendsto (fun L => image (P L).mix) atTop (𝓝 ω))
    (s : Finset (Word Cell)) :
    Tendsto (fun L => ∑ i, (P L).p i * scatter (P L) ω s i) atTop (𝓝 0) := by
  have hh (w) := (pool_var hw hm w Complex.reCLM Complex.abs_re_le_norm).add
    (pool_var hw hm w Complex.imCLM Complex.abs_im_le_norm)
  have he := tendsto_finsetSum s (fun w _ => hh w)
  simp only [add_zero,sum_const_zero] at he
  refine he.congr fun L => ?_
  simp only [← sum_add_distrib,scatter,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    simp [Complex.sq_norm,Complex.normSq_apply]
    ring

theorem Pool.find {P : Pool L} (hd : 0 < D) (hp : D ≤ ∑ i, P.p i * contrastSize b (P.m i))
    (s : Finset (Word Cell)) {ε : ℝ} (he : 0 < ε)
    (ht : (∑ i, P.p i * scatter P ω s i) < D*ε^2/4) :
    ∃ i, D/2 ≤ contrastSize b (P.m i) ∧ ∀ w ∈ s, ‖image (P.m i) w - ω w‖ < ε := by
  by_contra! h
  have hh (i) : ε^2 * contrastSize b (P.m i) ≤ ε^2 * (D/2) + 2*scatter P ω s i := by
    rcases le_total (D/2) (contrastSize b (P.m i)) with hi|hi
    · obtain ⟨w,hw,hv⟩ := h i hi
      have hl : ε^2 ≤ scatter P ω s i := (pow_le_pow_left₀ he.le hv 2).trans
        (single_le_sum (f := fun w => ‖image (P.m i) w - ω w‖^2) (fun _ _ => sq_nonneg _) hw)
      nlinarith only [hl,mul_le_mul_of_nonneg_left (contrast_le (P.mem i) b) (sq_nonneg ε),
        mul_pos (pow_pos he 2) hd]
    have hl : 0 ≤ scatter P ω s i := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hl,mul_le_mul_of_nonneg_left hi (sq_nonneg ε)]
  have hu := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hh i) (P.nn i)
  simp only [mul_add (P.p _),sum_add_distrib,mul_left_comm (P.p _) (ε^2),
    mul_left_comm (P.p _) 2,← mul_sum,← sum_mul,P.unit] at hu
  linarith only [hu,ht,mul_le_mul_of_nonneg_left hp (sq_nonneg ε)]

end XY.Square.Selection
