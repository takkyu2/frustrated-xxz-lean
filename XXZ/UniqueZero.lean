module

public import XXZ.WordMean

/-!
# All minimizers coincide when the maximal transverse moment vanishes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Generating

variable {t K μ : ℝ} {ω η : State}

theorem singleton_zero (hm : M t K μ = 0) (h : Minimizes t K μ ω) (a : Cell × Bool) :
    ω [a] = 0 := by
  have he : amplitude ω = 0 := norm_le_zero_iff.mp (by linarith [h.amplitude_le_M])
  obtain ⟨i,b⟩ := a
  have hi : ω [(i,b)] = ω [(0,b)] := by simpa using h.1.2 i [(0,b)]
  rw [hi]
  cases b
  · exact he
  · rw [creation_amplitude h.1.1,he,map_zero]

theorem mean_pair (ht : 0 < t) (hk : |K| ≤ 2*t) (hm : M t K μ = 0)
    (h : Minimizes t K μ ω) (hs : Symmetric ω) : MeanPair ω := by
  obtain ⟨η,k⟩ := extreme_exists t K μ
  have ha := agree_zero ht hk hm
  intro a b
  have hd (x : Cell) : charge ([a] ++ plane.word x [b]) = diff [a]+diff [b] := by
    change diff _ = _
    rw [diff_add,Shifts.word,diff_relabel]
  simp only [singleton_zero hm h a,zero_mul,sub_zero]
  by_cases he : diff [a]+diff [b] = 0
  · have hx (x : Cell) :
        ‖ω ([a] ++ plane.word x [b])‖ = (η ([a] ++ plane.word x [b])).re := by
      rw [Switch.neutral_norm ht h _ ((hd x).trans he),ha _ _ h k.1 _ ((hd x).trans he)]
    have hl := k.ergodic.cluster [a] [b]
    rw [singleton_zero hm k.1 a,zero_mul] at hl
    simp_rw [hx,← sample_re]
    exact Complex.continuous_re.continuousAt.tendsto.comp hl
  · simp only [fun x => hs _ ((hd x).trans_ne he),norm_zero,sample_const]
    exact tendsto_const_nhds

theorem adj_charge (w : Word Cell) : diff (adjW w) = -diff w := by
  induction w with
  | nil => simp [diff]
  | cons a w ih =>
    rw [show a :: w = [a]++w by rfl,adjW_append,diff_add,diff_add,ih]
    obtain ⟨i,b⟩ := a
    have he : diff (adjW [(i,b)]) = -diff [(i,b)] := by cases b <;> rfl
    rw [he]
    omega

theorem top_symmetric (ht : 0 < t) (hk : |K| ≤ 2*t) (hm : M t K μ = 0)
    (h : Minimizes t K μ ω) (hs : Symmetric ω) (k : Extremal t K μ η) : Symmetric η := by
  have ha := agree_zero ht hk hm
  have hx := ha.joint h hs
  intro w hw
  have he (x : Cell) : ω (adjW w ++ plane.word x w) = η (adjW w ++ plane.word x w) := by
    apply ha _ _ h k.1
    change diff _ = 0
    rw [diff_add,adj_charge,Shifts.word,diff_relabel,neg_add_cancel]
  have hz : Tendsto (fun L => sample L (fun x => η (adjW w ++ plane.word x w)))
      atTop (𝓝 0) := by
    have hu := words h.1 (fun x => stable_limit ht.le hk (position x) hx)
      (mean_pair ht hk hm h hs) (adjW w) w
    simp only [hs w hw,mul_zero,sub_zero,he] at hu
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_sample ..) hu
  have hy := tendsto_nhds_unique (k.ergodic.cluster (adjW w) w) hz
  rw [k.1.1.1.valid.conj,Complex.conj_mul',← Complex.ofReal_pow] at hy
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (Complex.ofReal_eq_zero.mp hy))

theorem unique_zero (ht : 0 < t) (hk : |K| ≤ 2*t) (hm : M t K μ = 0)
    (h : Minimizes t K μ ω) (k : Minimizes t K μ η) : ω = η := by
  obtain ⟨ξ,hξ,hξ'⟩ := symmetric_exists t K μ
  funext w
  apply equal_on (min_compact t K μ) h k w
  have he (a) (ha : Corner {ζ : State | Minimizes t K μ ζ} a) : Extremal t K μ a :=
    ⟨ha.1,fun _ _ hu hv hm => ha.2 _ hu _ hv hm⟩
  intro u v hu hv
  exact congrFun ((agree_zero ht hk hm).unique hu.1 hv.1
    (top_symmetric ht hk hm hξ hξ' (he _ hu)) (top_symmetric ht hk hm hξ hξ' (he _ hv))) w

theorem maximizer_unique (ht : 0 < t) (hk : |K| ≤ 2*t) (h : ω ∈ top t K μ)
    (k : η ∈ top t K μ) : ω = η := by
  rcases (M_nonneg t K μ).eq_or_lt with he|hp
  · exact unique_zero ht hk he.symm h.1 k.1
  · exact positive_unique ht hk hp h k

end XY.Square.Upper
