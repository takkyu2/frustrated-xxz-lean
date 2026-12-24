module

public import XXZ.Averages

/-!
# Spatial condensate of arbitrary minimizing states
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

open Set

variable {t K μ : ℝ} {ω η ξ : State}

theorem closed_all {X : Type} {ι : Sort*} [TopologicalSpace X] {P : X → ι → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

def oneBody (ω : State) (x : Cell) := (corr ω 0 x).re

theorem oneBody_diff (h : TI ω) (x y : Cell) : oneBody ω (y - x) = pair ω x y := by
  have hh := pair_shift h x (y-x)
  rw [add_sub_cancel] at hh
  exact hh.symm

theorem oneBody_kernel (h : TI ω) : Gram.IsKernel (oneBody ω) := by
  intro F
  have hm := h.1.valid.rep (inPatch F)
  refine ⟨_,fun x => ladder x false,hm,?_⟩
  intro i j
  rw [ladder_adj,Bool.not_false,← hop,← hop_word,hm.word,oneBody_diff h]
  rfl

theorem oneBody_bound (h : Local ω) (x : Cell) : |oneBody ω x| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (h.bound _)

theorem square_window (h : TI ω) (F : Finset Cell) :
    Gram.square (oneBody ω) F = window ω F := by
  simp only [Gram.square,Gram.cross,oneBody_diff h,window_eq]

theorem condensate_limit (h : TI ω) :
    Tendsto (fun L => window ω (Finset.univ.map (liftSite L))) atTop (𝓝 (condensate ω)) := by
  have he := (oneBody_kernel h).limit (oneBody_bound h.1)
  have hc : Gram.weight (oneBody ω) = condensate ω := by
    simp only [Gram.weight,condensate,square_window h]
  simpa only [Gram.sample_window,square_window h,hc] using he

theorem window_mid (F : Finset Cell) (hm : Mid ω η ξ) :
    window ω F = (window η F + window ξ F)/2 := by
  rw [← hm.eq]
  simp only [window,corr,Pi.add_apply,Pi.smul_apply,Complex.add_re,Complex.smul_re,
    smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem condensate_mid (h : TI ω) (hη : TI η) (hξ : TI ξ) (hm : Mid ω η ξ) :
    condensate ω = (condensate η + condensate ξ)/2 := by
  refine tendsto_nhds_unique (condensate_limit h) ?_
  simpa only [fun F => window_mid F hm] using
    (((condensate_limit hη).add (condensate_limit hξ)).div_const 2 :
      Tendsto (fun L => (window η (Finset.univ.map (liftSite L)) +
        window ξ (Finset.univ.map (liftSite L))) / 2) atTop (𝓝 _))

theorem condensate_range (h : TI ω) : 0 ≤ condensate ω ∧ condensate ω ≤ 1 := by
  refine ⟨(sq_nonneg _).trans (amplitude_le h),?_⟩
  have he := condensate_le h (Finset.singleton_nonempty 0)
  have heq : window ω {0} = rho ω := by simp [window,corr,rho]
  exact he.trans (heq.le.trans (rho_range h.1).2)

theorem le_condensate (h : TI ω) (x : ℝ) :
    x ≤ condensate ω ↔ ∀ F : Finset Cell, F.Nonempty → x ≤ window ω F := by
  refine ⟨fun he _ hF => he.trans (condensate_le h hF),fun he => ?_⟩
  apply le_csInf
  · exact ⟨_,{0},Finset.singleton_nonempty _,rfl⟩
  rintro _ ⟨F,hF,rfl⟩
  exact he _ hF

theorem condensate_attains (t K μ : ℝ) :
    ∃ ω, Minimizes t K μ ω ∧ ∀ η, Minimizes t K μ η → condensate η ≤ condensate ω := by
  let S : Set (State × ℝ) := {p | Minimizes t K μ p.1 ∧ p.2 ∈ Icc 0 1 ∧
    ∀ F : Finset Cell, F.Nonempty → p.2 ≤ window p.1 F}
  have hs : IsCompact S := by
    have hc : IsClosed {p : State × ℝ | ∀ F : Finset Cell, F.Nonempty → p.2 ≤ window p.1 F} :=
      closed_all fun F => closed_all fun _ =>
        isClosed_le continuous_snd ((continuous_window F).comp continuous_fst)
    have he := ((min_compact t K μ).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).inter_right hc
    convert he using 1
    ext p
    exact and_assoc.symm
  have hm (η : State) (h : Minimizes t K μ η) : (η,condensate η) ∈ S :=
    ⟨h,condensate_range h.1,(le_condensate h.1 _).mp le_rfl⟩
  obtain ⟨η,hη⟩ := ti_exists t K μ
  obtain ⟨⟨ω,x⟩,⟨h,_,he⟩,hh⟩ := hs.exists_isMaxOn ⟨_,hm η hη⟩ continuous_snd.continuousOn
  exact ⟨ω,h,fun θ ht => (hh (hm _ ht)).trans ((le_condensate h.1 _).mpr he)⟩

theorem maximizing_extreme (t K μ : ℝ) :
    ∃ ω, Extremal t K μ ω ∧ ∀ η, Minimizes t K μ η → condensate η ≤ condensate ω := by
  obtain ⟨v,hv,hmax⟩ := condensate_attains t K μ
  let S := {ω | Minimizes t K μ ω} ∩
    {ω | ∀ F : Finset Cell, F.Nonempty → condensate v ≤ window ω F}
  have hs : IsCompact S := (min_compact t K μ).inter_right (closed_all fun F =>
    closed_all fun _ => isClosed_le continuous_const (continuous_window F))
  have hmem : v ∈ S := ⟨hv,(le_condensate hv.1 _).mp le_rfl⟩
  obtain ⟨ω,⟨hw,hl⟩,_,he⟩ := peak hs hmem (f := fun _ => 0) continuous_const
    (fun _ _ _ _ => by norm_num)
  have heq := (le_condensate hw.1 _).mpr hl
  refine ⟨ω,⟨hw,?_⟩,fun η hη => (hmax η hη).trans heq⟩
  intro η ξ hη hξ hm
  have hmid := condensate_mid hw.1 hη.1 hξ.1 hm
  exact he η ⟨hη,(le_condensate hη.1 _).mp (by linarith only [hmid,hmax _ hξ,heq])⟩
    ξ ⟨hξ,(le_condensate hξ.1 _).mp (by linarith only [hmid,hmax _ hη,heq])⟩ hm

theorem Minimizes.condensate_le (h : Minimizes t K μ ω) :
    condensate ω ≤ (M t K μ)^2 / 4 := by
  obtain ⟨η,hη,hmax⟩ := maximizing_extreme t K μ
  apply (hmax _ h).trans
  rw [hη.condensed]
  have hle := hη.1.amplitude_le_M
  nlinarith [sq_le_sq₀ (show 0 ≤ 2 * ‖amplitude η‖ by positivity) (M_nonneg t K μ) |>.mpr hle]

theorem Minimizes.condensate_eq (h : Minimizes t K μ ω) (he : transverse ω = M t K μ) :
    condensate ω = (M t K μ)^2 / 4 := by
  apply le_antisymm h.condensate_le
  rw [transverse_eq h.1.1] at he
  have heq : 2 * ‖amplitude ω‖ = M t K μ :=
    le_antisymm h.amplitude_le_M (by linarith [Complex.re_le_norm (amplitude ω)])
  rw [← heq]
  linarith [amplitude_le h.1]

theorem positive_iff_condensation (t K μ : ℝ) :
    0 < M t K μ ↔ ∃ ω, Minimizes t K μ ω ∧ 0 < condensate ω := by
  constructor
  · intro hm
    obtain ⟨ω,h,_,he⟩ := maximal_condensate t K μ
    exact ⟨ω,h.1,he.symm ▸ (by positivity : 0 < (M t K μ)^2 / 4)⟩
  rintro ⟨ω,h,hp⟩
  have hw := hp.trans_le h.condensate_le
  exact lt_of_le_of_ne (M_nonneg _ _ _) fun he => by rw [← he] at hw; norm_num at hw

end XY.Square
