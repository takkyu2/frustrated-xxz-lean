module

public import XXZ.FieldPath
public import XXZ.Coherence

/-!
# Neutral uniqueness at the isotropic boundary in every nonzero field
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

open Spectral
variable {z : ℂ} {D E : Spot}

variable {e : Bool} {f : Curve}

theorem field_pair (hr : Region t (2*t) μ) (hn : μ ≠ 4*t)
    (hw : AlignedState t (2*t) μ ω) (hη : Minimizes t (2*t) μ η)
    (hm : transverse η = M t (2*t) μ) :
    oneBody ω = oneBody η := by
  funext i
  by_cases hi : 0 = i
  · subst i
    exact fixed hr.pos hr.upper hr.lower hη _ hw.minimum
  have hx := path_mass hr hn hw hη hm 0 i
  have hy := transverse_size hr hw hη hm 0 i
  rw [(spin_diff true 0 i).turned_size hw,
    (spin_diff true 0 i).turned_size (top_aligned hr hη hm),Bool.not_true] at hy
  unfold SameMass at hx
  rw [diff_mass hw.minimum,diff_mass hη] at hx hy
  change pair ω 0 i = pair η 0 i
  linarith only [hx,hy,both_dots hw.minimum hi,both_dots hη hi]

theorem field_max (hr : Region t (2*t) μ) (hn : μ ≠ 4*t)
    (hw : AlignedState t (2*t) μ ω) : transverse ω = M t (2*t) μ := by
  obtain ⟨η,hη,hm,_⟩ := M_attained t (2*t) μ
  have he (u : State) (h : TI u) : Gram.weight (oneBody u) = condensate u := by
    simp only [Gram.weight,condensate,square_window h]
  have hx := he ω hw.minimum.1
  rw [field_pair hr hn hw hη.1 hm,he η hη.1.1,hη.1.condensate_eq hm,hw.condensed] at hx
  rw [transverse_eq hw.minimum.1.1]
  exact (sq_eq_sq₀ (mul_nonneg (by norm_num) hw.nonneg) hr.ordered.le).mp (by linarith)

theorem field_agree (ht : 0 < t) (hn : μ ≠ 4*t) : Agree t (2*t) μ := by
  have hk : |2*t| ≤ 2*t := (abs_of_pos (by positivity)).le
  rcases (M_nonneg t (2*t) μ).eq_or_lt with he | hp
  · exact Upper.agree_zero ht hk he.symm
  have hr : Region t (2*t) μ := ⟨ht,le_rfl,by linarith,hp⟩
  intro ω η hw hv w hc
  apply Upper.equal_on (min_compact t (2*t) μ) hw hv w
  intro a b ha hb
  obtain ⟨u,hu,hua,_⟩ := aligned_choice ht
    (show Extremal t (2*t) μ a from ⟨ha.1,fun u v i j => ha.2 u i v j⟩)
  obtain ⟨v,hv,hvb,_⟩ := aligned_choice ht
    (show Extremal t (2*t) μ b from ⟨hb.1,fun u v i j => hb.2 u i v j⟩)
  rw [hua w hc,hvb w hc,Upper.maximizer_unique ht hk
    (show u ∈ Upper.top t (2*t) μ from ⟨hu.minimum,field_max hr hn hu⟩)
    (show v ∈ Upper.top t (2*t) μ from ⟨hv.minimum,field_max hr hn hv⟩)]

end Iso

end XY.Square.Pulse
