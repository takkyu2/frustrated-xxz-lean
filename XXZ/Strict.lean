module

public import XXZ.Cylinders

/-!
# Strict positivity of all finite neutral matrix elements in the unsaturated band
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Switch

open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {ω : State} {t K μ : ℝ} {T : PermSeq}

def flags (a : Config X) : Word X := Finset.univ.toList.map fun i => (i,a i)

theorem flags_cyl (a : Config X) (f : X ↪ Cell) :
    cyl (relabel f (flags a)) = relabel f (matrixWord a a) := by
  rw [← cyl_relabel]
  simp [cyl,flags,matrixWord,matrixList,List.flatMap_map]

theorem diag_pos (ht : 0 < t) (hμ : μ ∈ band t K) (h : Minimizes t K μ ω)
    (f : X ↪ Cell) (a : Config X) : 0 < Diag.prob (pull f ω) a := by
  let w := relabel f (matrixWord a a)
  obtain ⟨η,hη,hv,he⟩ := peak (min_compact t K μ) h (f := fun n => -(n w).re)
    (by fun_prop) (by
      intro u v n hn
      simp only [hn w,Complex.div_ofNat_re,Complex.add_re]
      ring)
  have hx : Extremal t K μ η := ⟨hη,fun _ _ hi hj hm => he _ hi _ hj hm⟩
  have hn : ((relabel f (flags a)).map Prod.fst).Nodup := by
    simp only [flags,relabel,List.map_map,Function.comp_def]
    exact (Finset.nodup_toList Finset.univ).map f.injective
  have hp := cyl_ergodic ht hμ hx _ hn
  have hg := cyl_norm ht hx.1 (relabel f (flags a))
  rw [flags_cyl] at hp hg
  refine lt_of_lt_of_le ((norm_pos_iff.mpr hp).trans_eq hg) ?_
  exact neg_le_neg_iff.mp hv

def small (P B : LawSeq) (T : PermSeq) : LawSeq := fun L σ =>
  if P L σ ≤ P L ((T L).symm σ) then B L ((T L).symm σ) else 0

theorem small_test (P B : LawSeq) (T : PermSeq) (hb : ∀ L, TestFn (B L)) :
    ∀ L, TestFn (small P B T L) := by
  intro L σ
  unfold small
  split
  · exact hb L _
  · norm_num

theorem small_upper {P B : LawSeq} (hp : ∀ L, ProbLaw (P L)) (hb : ∀ L, TestFn (B L))
    (T : PermSeq) (L) :
    expect (P L) (small P B T L) ≤ expect (travel (P L) (T L)) (B L) := by
  unfold expect
  rw [← Equiv.sum_comp (T L)]
  refine Finset.sum_le_sum fun σ _ => ?_
  simp only [small,Equiv.symm_apply_apply]
  split
  · rename_i he
    refine mul_le_mul_of_nonneg_right ?_ (hb L _).1
    calc
      _ = √(P L (T L σ)) * √(P L (T L σ)) := (mul_self_sqrt ((hp _).nonneg _)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (sqrt_le_sqrt he) (sqrt_nonneg _)
  · rw [mul_zero]
    exact mul_nonneg (travel_nonneg ..) (hb _ _).1

theorem small_lower {P B : LawSeq} (hp : ∀ L, ProbLaw (P L)) (hb : ∀ L, TestFn (B L))
    (T : PermSeq) (L) :
    expect (P L) (B L) ≤ expect (travel (P L) (T L)) (B L) +
      expect (P L) (small P B T L ∘ T L) := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  simp only [small,Function.comp_apply,Equiv.symm_apply_apply]
  split
  · exact le_add_of_nonneg_left (mul_nonneg (travel_nonneg ..) (hb _ _).1)
  · rename_i he
    rw [mul_zero,add_zero]
    refine mul_le_mul_of_nonneg_right ?_ (hb L _).1
    calc
      _ = √(P L σ) * √(P L σ) := (mul_self_sqrt ((hp _).nonneg _)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (le_of_not_ge he)) (sqrt_nonneg _)

theorem Walk.lift (h : Local ω) (hw : Walk ω T) (B : LawSeq) (hb : ∀ L, TestFn (B L))
    (hv : Vanish (fun L => travel (boxLaw ω L) (T L)) B) : Vanish (boxLaw ω) B := by
  have hp := box_prob h
  have hs := small_test (boxLaw ω) B T hb
  have hh := hw.1 _ hs (squeeze_zero (fun L => expect_nonneg (hp L).nonneg (hs L))
    (small_upper hp hb T) hv)
  unfold Vanish at *
  have he := hv.add hh
  rw [add_zero] at he
  exact squeeze_zero (fun L => expect_nonneg (hp L).nonneg (hb L)) (small_lower hp hb T) he

omit [Fintype Y] in
theorem select_flags (f : X ↪ Y) (a : Config X) (σ : Config Y) :
    select (relabel f (flags a)) σ = if σ ∘ f = a then 1 else 0 := by
  have he : Fits (σ ∘ f) (flags a) ↔ σ ∘ f = a := by
    simp only [flags,Fits,List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,
      forall_true_left,funext_iff]
  simp only [select,fits_map,he]

theorem marked_sum (p : Config Y → ℝ) (f : X ↪ Y) (a : Config X) :
    expect p (select (relabel f (flags a))) = ∑ u, p (glue f u a) := by
  rw [expect,sum_slice f]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [select_flags,glue_comp]

theorem strict_entry (ht : 0 < t) (hμ : μ ∈ band t K) (h : Minimizes t K μ ω)
    (f : X ↪ Cell) (a b : Config X) (hab : countBits a = countBits b) :
    0 < (Diag.entry (pull f ω) a b).re := by
  let w := relabel f (matrixWord a b)
  change 0 < (ω w).re
  obtain ⟨hv,he⟩ := exact_entry ht h f a b hab
  refine lt_of_le_of_ne ((norm_nonneg _).trans_eq he) ?_
  intro hz
  rw [← hz] at hv
  obtain ⟨T,hT,hc⟩ := walk_config ht h f a b hab
  have hl : Vanish (fun L => travel (boxLaw ω L) (T L)) (mark (relabel f (flags a))) := by
    apply Tendsto.congr' _ hv
    filter_upwards [project_eventually_injective f,hc] with L hi hc'
    let g := reduction L f hi
    simp only [mark,relabel_comp,light]
    change (Diag.entry (pull g (root (boxLaw ω L))) a b).re =
      expect _ (select (relabel g (flags a)))
    rw [marked_sum,slice_affinity,Complex.ofReal_re]
    exact Finset.sum_congr rfl fun u _ => by unfold travel; rw [hc' hi u]
  have hh := hT.lift h.1.1 _ (mark_test _) hl
  have hh' := tendsto_nhds_unique (mark_limit h.1 _) hh
  rw [flags_cyl] at hh'
  exact (diag_pos ht hμ h f a).ne' hh'

theorem strict_word (ht : 0 < t) (hμ : μ ∈ band t K) (h : Minimizes t K μ ω)
    (f : X ↪ Cell) (w : Word X) (hw : charge (relabel f w) = 0) (hne : wordOp w ≠ 0) :
    0 < (ω (relabel f w)).re := by
  change diff (relabel f w) = 0 at hw
  rw [diff_relabel] at hw
  have hh : ∃ a b, wordOp w a b ≠ 0 := by
    by_contra! he
    exact hne (Matrix.ext he)
  obtain ⟨a,b,ha⟩ := hh
  have hr : Rep (pull f ω) := ensemble_family (h.1.1 _ _)
  change 0 < (pull f ω w).re
  rw [← hr.word,moment,Complex.re_sum]
  have hn (i j : Config X) (hij : wordOp w i j ≠ 0) :
      0 < (wordOp w i j * pull f ω (matrixWord i j)).re := by
    rw [(word_binary w i j).resolve_left hij,one_mul]
    exact strict_entry ht hμ h f i j (weight_neutral w hw _ _ hij)
  have hu (i j : Config X) : 0 ≤ (wordOp w i j * pull f ω (matrixWord i j)).re := by
    by_cases hi : wordOp w i j = 0
    · simp [hi]
    exact (hn i j hi).le
  simp only [Complex.re_sum]
  exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hu i j)
    ⟨a,Finset.mem_univ _,Finset.sum_pos' (fun j _ => hu a j) ⟨b,Finset.mem_univ _,hn _ _ ha⟩⟩

theorem strict_corr (ht : 0 < t) (hμ : μ ∈ band t K) (h : Minimizes t K μ ω)
    (x y : Cell) : 0 < (corr ω x y).re := by
  by_cases hx : x = y
  · change 0 < pair ω x y
    rw [hx,diag_pair h.1]
    exact (interior_density ht hμ h).1
  have hn : wordOp [(false,true),(true,false)] ≠ 0 := by
    intro he
    have hk := congrArg (fun A : Op Bool => (A *ᵥ (fun _ => (1:ℂ))) (fun b => !b)) he
    simp [← Matrix.mulVec_mulVec,ladder_apply] at hk
  exact strict_word ht hμ h (pairEmb hx) _ (by simp [charge,relabel]) hn

end Switch

end XY.Square
