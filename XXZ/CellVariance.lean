module

public import XXZ.CellLimit

/-!
# Vanishing cell variance from translation-independent correlation limits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace CellOrder

open Finset

variable {L : ℕ} {t K μ : ℝ} {ω η ξ : State} {x y : Cell} {u v w : Word Cell}

theorem zero_block {f : Site L → ℂ}
    (h : block L (fun i => conj (f i) * f i) = 0) (i : Site L) : f i = 0 := by
  have he := congrArg Complex.re h
  simp only [block,Complex.re_sum,Complex.smul_re,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.ofReal_re,smul_eq_mul,Complex.zero_re] at he
  have hp := (inv_pos.mpr (volume_pos L)).ne'
  have hv := (sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (inv_nonneg.mpr (volume_pos L).le) (sq_nonneg ‖f j‖)).mp he i (mem_univ _)
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hv).resolve_left hp))

theorem expr (ω : State) (w : Word Cell) (x y : Cell) (i : Site L) :
    conj (values ω w x i - values ω w y i) * (values ω w x i - values ω w y i) =
      conj (values ω w x i) * values ω w x i - conj (values ω w x i) * values ω w y i -
      (conj (values ω w y i) * values ω w x i - conj (values ω w y i) * values ω w y i) := by
  rw [map_sub,sub_mul,mul_sub,mul_sub]

theorem Pure.uniform (h : Pure t K μ L ω) (w : Word Cell) {c : ℂ}
    (hc : Tendsto (fun z => cellMean L ω (adjW w ++ plane.word z w)) cofinite (𝓝 c))
    (x : Cell) : ω (plane.word x w) = ω w := by
  have hz : block L (fun i => conj (values ω w x i - values ω w 0 i) *
      (values ω w x i - values ω w 0 i)) = 0 := by
    have he : second L ω w x x - second L ω w x 0 -
        (second L ω w 0 x - second L ω w 0 0) = 0 := by
      simp only [h.asymptotic w hc,sub_self]
    simpa only [expr,second,block,smul_sub,sum_sub_distrib] using he
  have he := sub_eq_zero.mp (zero_block hz 0)
  have hv : liftSite L 0 = 0 := by simp [liftSite]
  simpa only [values,hv,zero_add,atPos,plane.origin] using he

theorem Pure.identify (h : Pure t K μ L ω) (hc : Clusters (cellMean L ω)) :
    cellMean L ω = ω :=
  mean_of_ti ⟨h.min.1.1,fun x w => h.uniform w (hc (adjW w) w) x⟩ L

theorem Pure.ti (h : Pure t K μ L ω) (ht : 0 < t) (hk : |K| ≤ 2*t)
    (ha : Agree t K μ) : TI ω := by
  obtain ⟨η,he,hm,_⟩ := M_attained t K μ
  refine ⟨h.min.1.1,fun x w => h.uniform w (c := η (adjW w) * η w) ?_ x⟩
  apply (Pulse.Iso.top_clusters ht hk he.1 hm (adjW w) w).congr
  intro z
  apply ha _ _ he.1 h.min.2
  change diff (adjW w ++ plane.word z w) = 0
  rw [diff_add,Upper.adj_charge,Shifts.word,diff_relabel,neg_add_cancel]

theorem equal_words {S : Set State} (hs : IsCompact S) (h : ω ∈ S)
    (hc : ∀ a, Upper.Corner S a → a u = a v) : ω u = ω v := by
  let z := ω u - ω v
  let f := fun η : State => (conj z * (η u - η v)).re
  have hf : Continuous f := by unfold f; fun_prop
  have ha (a b w : State) (hm : Mid w a b) : f w = (f a + f b)/2 := by
    unfold f
    rw [hm u,hm v,show (a u+b u)/2 - (a v+b v)/2 =
      ((a u-a v)+(b u-b v))/2 by ring,← mul_div_assoc,mul_add]
    simp
  obtain ⟨a,ha',hl,hm⟩ := peak hs h hf ha
  have he : (conj z * z).re ≤ 0 := hl.trans_eq (by simp [f,hc a ⟨ha',hm⟩])
  rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [he,norm_nonneg z] : ‖z‖ = 0))

theorem collapse (ht : 0 < t) (hk : |K| ≤ 2*t) (ha : Agree t K μ) :
    PeriodicMin t K μ L ω ↔ Minimizes t K μ ω := by
  refine ⟨fun h => ?_,fun h => periodic_of_min h L⟩
  have hti : TI ω := by
    refine ⟨h.1.1, fun x w => equal_words (compact_min t K μ L) h ?_⟩
    exact fun η he => (Pure.ti he ht hk ha).2 x w
  exact (mean_of_ti hti L) ▸ h.2

theorem away (ht : 0 < t) (hk : |K| < 2*t ∨ (K = 2*t ∧ μ ≠ 4*t)) :
    PeriodicMin t K μ L ω ↔ Minimizes t K μ ω := by
  rcases hk with hk | ⟨rfl,hn⟩
  · exact collapse ht hk.le (Selection.plane_agreement ht hk μ)
  exact collapse ht (abs_of_pos (by positivity : 0 < 2*t)).le (Pulse.Iso.field_agree ht hn)

end CellOrder

end XY.Square
