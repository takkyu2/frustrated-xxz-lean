module

public import XXZ.ContactX

/-!
# Realizing a maximal state by clean positive-source ground vectors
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

variable {X : Type} [Fintype X] {q : Box t K μ} {s : Series t K μ η}
  {h δ : ℝ} {L : ℕ} {φ : Wave (Site L)}

open Switch

def PureField (q : Box t K μ) :=
  ∃ E, q.H = gapOp t K μ q.h E q.L ∧ FieldGround t K μ q.h E q.L q.v

theorem pure_gap (t K μ h E : ℝ) (L : ℕ) :
    Selection.changed t K μ h L (fun _ => -E) = gapOp t K μ h E L := by
  rw [Selection.changed,gapOp,sub_eq_add_neg]
  congr 1
  ext i j
  by_cases he : i = j <;> simp [Diag.op,he]

def fromField {E : ℝ} (hh : 0 < h) (hg : FieldGround t K μ h E L φ) (hu : UniformWave φ)
    (hr : Upper.Plain φ) (hn : ∀ σ, 0 ≤ (φ σ).re) : Box t K μ where
  L := L
  v := φ
  h := h
  F := fun _ => -E
  ε := h
  unit := hg.unit
  real := hr
  nn := hn
  uniform := hu
  field := hh
  bound := le_rfl
  small := by intro i σ τ _; simpa using hh.le
  pos := by rw [pure_gap]; exact ev_real_le_posSemidef (gap_hermitian _ _ _ _ _ _) hg.lower
  ground := by rw [pure_gap]; exact hg.zero

theorem source_box (ht : 0 < t) (hw : Minimizes t K μ η) (hm : transverse η = M t K μ)
    (hh : 0 < h) (n : ℕ) :
    ∃ q : Box t K μ, n ≤ q.L ∧ Even (q.L+3) ∧ q.h = h ∧ q.ε = h ∧ PureField q ∧
      M t K μ ≤ 2*(amplitude q.state).re + h := by
  obtain ⟨m,hm'⟩ := eventually_atTop.1 ((excess_zero hw).eventually
    (gt_mem_nhds (show 0 < h^2 by positivity)))
  let L := 2*(n+m)+1
  have hL : n ≤ L := by unfold L; omega
  have he := hm' L (by unfold L; omega)
  obtain ⟨E,v,hv,hu⟩ := uniform_field ht K μ hh.le L
  have hg := hv.modulus ht.le hh.le
  have hu' : UniformWave (modulus v) := by
    intro x
    funext σ
    exact congrArg (fun z : ℂ => (‖z‖:ℂ)) (congrFun (hu x) σ)
  have hz := Upper.slack_estimate hg hu' hw hm
  have hy : 0 ≤ Upper.slack t K μ h E L (sampleBox η L) :=
    div_nonneg (sub_nonneg.mpr (hg.le_total (sampleBox_mem hw.1.1 _))) (volume_pos _).le
  let q := fromField hh hg hu' (Upper.plain_modulus _) (fun σ => by simp [modulus])
  refine ⟨q,hL,⟨n+m+2,by unfold q fromField L; dsimp; omega⟩,rfl,rfl,⟨E,pure_gap ..,hg⟩,?_⟩
  change M t K μ ≤ 2*(amplitude (inBox L (modulus v))).re + h
  apply le_of_mul_le_mul_left _ hh
  linarith only [hy,hz,show excess t K μ η L < h^2 from he]

theorem even_series (ht' : 0 < t) (hk' : |K| ≤ 2*t) (hw : Minimizes t K μ η)
    (hm : transverse η = M t K μ) :
    ∃ s : Series t K μ η, (∀ i, PureField (s.p i)) ∧ ∀ i, Even ((s.p i).L+3) := by
  let h (i : ℕ) := 1 / ((i:ℝ)+1)
  have hp (i) : 0 < h i := by unfold h; positivity
  have hs (i) : h i ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  choose q hq hpar he he' hfield hv using fun i => source_box ht' hw hm (hp i) i
  choose E hH hpure using hfield
  let b (i) : ProbeBox t K μ :=
    ⟨(q i).L,(q i).h,E i,(q i).v,hpure i,(q i).uniform, (q i).field.le, (he i).le.trans (hs i)⟩
  have ht : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Exhausts b := ⟨tendsto_atTop_mono hq tendsto_id,ht.congr fun i => (he i).symm⟩
  obtain ⟨ω,hω,u,hg,hl⟩ := hu.sublimit
  have ha := Complex.continuous_re.continuousAt.tendsto.comp
    (continuous_amplitude.continuousAt.tendsto.comp hl)
  have hk : M t K μ ≤ 2 * (amplitude ω).re + 0 :=
    ge_of_tendsto' ((ha.const_mul 2).add (ht.comp hg.tendsto_atTop)) (fun i => hv (u i))
  have hx : transverse ω = M t K μ := by
    apply le_antisymm hω.le_M
    simpa only [add_zero,transverse_eq hω.1.1] using hk
  rw [Upper.maximizer_unique ht' hk' (show ω ∈ Upper.top t K μ from ⟨hω,hx⟩)
    ⟨hw,hm⟩] at hl
  exact ⟨⟨fun i => q (u i),hu.large.comp hg.tendsto_atTop,
    (ht.comp hg.tendsto_atTop).congr fun i => (he' _).symm,hl⟩,fun i => ⟨_,hH _,hpure _⟩,fun i => hpar _⟩


theorem source_series (ht : 0 < t) (hk : |K| ≤ 2*t) (hw : Minimizes t K μ η)
    (hm : transverse η = M t K μ) :
    ∃ s : Series t K μ η, ∀ i, PureField (s.p i) := by
  obtain ⟨s,hs,_⟩ := even_series ht hk hw hm
  exact ⟨s,hs⟩

structure Zone (t K : ℝ) : Prop where
  pos : 0 < t
  bound : |K| ≤ 2*t

theorem Region.zone (hr : Region t K μ) : Zone t K := ⟨hr.pos,hr.bound⟩

theorem pure_series (hr : Region t K μ) (hw : Minimizes t K μ η)
    (hm : transverse η = M t K μ) :
    ∃ s : Series t K μ η, ∀ i, PureField (s.p i) :=
  source_series hr.pos hr.bound hw hm

end Iso

end XY.Square.Pulse
