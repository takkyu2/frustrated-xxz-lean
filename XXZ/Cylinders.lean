module

public import XXZ.Affinity
public import XXZ.Fields

/-!
# Full support of occupation cylinders between the two saturation fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Switch

variable {X Y : Type} {ω : State} {t K μ : ℝ}

def cyl (l : Word X) : Word X := l.flatMap fun j => letter j.1 j.2 j.2

def Fits (σ : Config X) (l : Word X) := ∀ z ∈ l, σ z.1 = z.2

def select (l : Word X) (σ : Config X) : ℝ := if Fits σ l then 1 else 0

theorem cyl_relabel (f : X → Y) (l : Word X) :
    relabel f (cyl l) = cyl (relabel f l) := by
  induction l with
  | nil => rfl
  | cons z w ih =>
    obtain ⟨x,b⟩ := z
    simp only [cyl,List.flatMap_cons,relabel_append,relabel_cons] at *
    rw [ih]
    simp [letter]

theorem fits_map (f : X → Y) (σ : Config Y) (l : Word X) :
    Fits σ (relabel f l) ↔ Fits (σ ∘ f) l := by
  simp only [Fits,relabel,List.forall_mem_map]
  rfl

theorem fits_cons (z : X × Bool) (l : Word X) (σ) :
    Fits σ (z::l) ↔ σ z.1 = z.2 ∧ Fits σ l := by simp [Fits]

theorem cyl_action [Fintype X] (l : Word X) (ψ : Wave X) (σ) :
    (wordOp (cyl l) *ᵥ ψ) σ = if Fits σ l then ψ σ else 0 := by
  induction l generalizing σ with
  | nil => simp [cyl,Fits]
  | cons z l ih =>
    rw [show cyl (z::l) = letter z.1 z.2 z.2 ++ cyl l from rfl,
      wordOp_append,← Matrix.mulVec_mulVec,letter_action,fits_cons]
    by_cases h : σ z.1 = z.2
    · rw [ite_eq_left h,← h,Function.update_eq_self,ih]
      simp
    · simp [h]

theorem cyl_eval [Fintype X] {m : Table X} (hm : Rep m) (l : Word X) :
    (m (cyl l)).re = expect (Diag.prob m) (select l) := by
  obtain ⟨ψ,rfl⟩ := hm
  change (family ψ (cyl l)).re = Diag.mean (family ψ) (select l)
  rw [Diag.mean_family]
  simp only [family,Finset.sum_apply,Complex.re_sum,pureMoments,ev,cyl_action]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : Fits σ l
  · simp [h,select,Complex.conj_mul',← Complex.ofReal_pow]
  · simp [h,select]

def mark (l : Word Cell) : LawSeq := fun L => select (relabel (project L) l)

theorem mark_test (l : Word Cell) (L) : TestFn (mark l L) := by
  intro σ
  unfold mark select
  split <;> norm_num

theorem mark_limit (h : TI ω) (l : Word Cell) :
    Tendsto (fun L => expect (boxLaw ω L) (mark l L)) atTop (𝓝 (ω (cyl l)).re) := by
  refine (re_limit (tendsto_pi_nhds.mp (approx_limit h) (cyl l))).congr' ?_
  exact Eventually.of_forall fun L => by
    simp only [approx,cyl_relabel,cyl_eval (ensemble_family (sampleBox_mem h.1 _)),mark,boxLaw]

theorem cyl_norm (ht : 0 < t) (h : Minimizes t K μ ω) (l : Word Cell) :
    ‖ω (cyl l)‖ = (ω (cyl l)).re := by
  apply neutral_norm ht h
  change diff (cyl l) = 0
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [show cyl (z::l) = letter z.1 z.2 z.2 ++ cyl l from rfl,diff_add,diff_letter,sub_self,ih,add_zero]

theorem swap_mark {l : Word Cell} {x y : Cell} (b : Bool)
    (hx : x ∉ l.map Prod.fst) (hy : y ∉ l.map Prod.fst) :
    ∀ᶠ L in atTop, mark ((x,b)::l) L ∘ across x y L = mark (l ++ [(y,b)]) L := by
  have hv : ∀ᶠ L in atTop, ∀ i ∈ (l.map Prod.fst).toFinset,
      project L i ≠ project L x ∧ project L i ≠ project L y :=
    (eventually_all_finset _).mpr fun i hi => ((project_eventually_eq i x).and
      (project_eventually_eq i y)).mono fun _ hh =>
      ⟨mt hh.1 (by rintro rfl; exact hx (List.mem_toFinset.mp hi)),
       mt hh.2 (by rintro rfl; exact hy (List.mem_toFinset.mp hi))⟩
  filter_upwards [hv] with L hl
  funext σ
  have he : Fits (across x y L σ ∘ project L) l ↔ Fits (σ ∘ project L) l := by
    unfold Fits
    refine forall_congr' fun z => forall_congr' fun hz => ?_
    have hf := hl z.1 (List.mem_toFinset.mpr (List.mem_map_of_mem hz))
    simp only [Function.comp_apply,across,Diag.flip,Equiv.coe_fn_mk,
      Equiv.swap_apply_of_ne_of_ne hf.1 hf.2]
  have hh : Fits (σ ∘ project L) (l ++ [(y,b)]) ↔ σ (project L y) = b ∧ Fits (σ ∘ project L) l := by
    constructor
    · exact fun h => ⟨h (y,b) (by simp),fun z hz => h z (List.mem_append_left _ hz)⟩
    · rintro ⟨hu,hv⟩ z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact hv z hz
      · obtain rfl := List.mem_singleton.mp hz
        exact hu
  simp only [mark,select,Function.comp_apply,fits_map,fits_cons,he,hh]
  simp [across,Diag.flip]

theorem cyl_transfer (ht : 0 < t) (h : Minimizes t K μ ω)
    {l : Word Cell} {x y : Cell} {b : Bool} (hx : x ∉ l.map Prod.fst) (hy : y ∉ l.map Prod.fst)
    (hz : ω (cyl ((x,b)::l)) = 0) : ω (cyl (l ++ [(y,b)])) = 0 := by
  have hv : Vanish (boxLaw ω) (mark ((x,b)::l)) := by
    unfold Vanish
    simpa only [hz,Complex.zero_re] using mark_limit h.1 ((x,b)::l)
  have he := (walk_any ht h x y).1 _ (mark_test _) hv
  have hu : Vanish (boxLaw ω) (mark (l ++ [(y,b)])) := by
    refine Tendsto.congr' ?_ he
    filter_upwards [swap_mark b hx hy] with L hL
    rw [hL]
  apply norm_eq_zero.mp
  rw [cyl_norm ht h]
  exact tendsto_nhds_unique (mark_limit h.1 _) hu

theorem cyl_ergodic (ht : 0 < t) (hμ : μ ∈ band t K) (h : Extremal t K μ ω)
    (l : Word Cell) (hl : (l.map Prod.fst).Nodup) : ω (cyl l) ≠ 0 := by
  induction l with
  | nil =>
    have he : ω [] = 1 := by
      have h₀ := ensemble_empty (h.1.1.1 _ (single 0))
      exact h₀
    exact he.trans_ne one_ne_zero
  | cons z l ih =>
    obtain ⟨x,b⟩ := z
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    intro hz
    have hzero : ∀ᶠ y in cofinite, ω (cyl l ++ plane.word y (letter (0:Cell) b b)) = 0 := by
      filter_upwards [(l.map Prod.fst).toFinset.eventually_cofinite_notMem] with y hy
      have he := cyl_transfer ht h.1 hx (by simpa using hy : y ∉ l.map Prod.fst) hz
      simpa [cyl,plane,Shifts.word,letter] using he
    have he := tendsto_nhds_unique (h.ergodic.cluster (cyl l) (letter 0 b b)) (sample_finite hzero)
    have hh := (mul_eq_zero.mp he).resolve_left (ih hl)
    obtain ⟨ha,hb,_⟩ := interior_density ht hμ h.1
    cases b
    · have hk : (ω (letter 0 false false)).re = 1 - rho ω := rho_holes h.1.1.1
      rw [hh,Complex.zero_re] at hk
      linarith
    · change rho ω > 0 at ha
      have hk : rho ω = 0 := congrArg Complex.re hh
      linarith

end Switch

end XY.Square
