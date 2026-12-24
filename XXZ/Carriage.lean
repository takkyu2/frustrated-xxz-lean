module

public import XXZ.Quasi

/-!
# Moving a prescribed configuration with its exterior fixed
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Switch

variable {ω : State} {x y z : Cell} {t K μ : ℝ} {T U : PermSeq} {X Y : Type}

theorem Walk.congr (h : Walk ω T) (he : ∀ᶠ L in atTop, T L = U L) : Walk ω U := by
  constructor
  · intro k hk hv
    refine Tendsto.congr' ?_ (h.1 k hk hv)
    filter_upwards [he] with L hl
    simp only [hl]
  · refine Tendsto.congr' ?_ h.2
    filter_upwards [he] with L hl
    simp only [hl]

def across (x y : Cell) : PermSeq := fun L => Diag.flip (project L x) (project L y)

theorem walk_self (h : Local ω) (x) : Walk ω (across x x) := by
  apply (walk_id h).congr
  exact Eventually.of_forall fun L => by ext σ i; simp [across,Diag.flip]

theorem walk_link (ht : 0 < t) (h : Minimizes t K μ ω) (x) (a) :
    Walk ω (across x (x+step a)) := by
  apply (walk_swaps ht h (fun L => project L x) a).congr
  exact Eventually.of_forall fun L => by simp only [across,project_add]; rfl

theorem walk_symm (h : Walk ω (across x y)) : Walk ω (across y x) := by
  apply h.congr
  exact Eventually.of_forall fun L => by ext σ i; simp [across,Diag.flip,Equiv.swap_comm]

theorem walk_chain (h : Local ω) (hx : Walk ω (across x y)) (hy : Walk ω (across y z)) :
    Walk ω (across x z) := by
  by_cases he : x = y
  · rwa [he]
  by_cases hf : x = z
  · rw [hf]
    exact walk_self h _
  apply (Walk.trans h hy (Walk.trans h hx hy)).congr
  filter_upwards [project_eventually_eq x y,project_eventually_eq x z] with L hu hv
  ext σ i
  have hw := Equiv.swap_mul_swap_mul_swap (mt hu he) (mt hv hf)
  rw [Equiv.swap_comm (project L z)] at hw
  exact congrArg σ (congrArg (fun q : Equiv.Perm (Site L) => q i) hw)

theorem walk_any_of (h : Local ω) (hh : ∀ x a, Walk ω (across x (x+step a))) (x y : Cell) :
    Walk ω (across x y) := by
  let f := fun u => Walk ω (across x u)
  have hs (a : Bool) (z) : f (z + step a) = f z := by
    have hw := hh z a
    exact propext ⟨fun hh => walk_chain h hh (walk_symm hw),
      fun hh => walk_chain h hh hw⟩
  change f y
  rw [constant_of_steps f hs y,← constant_of_steps f hs x]
  exact walk_self h _

theorem walk_any (ht : 0 < t) (h : Minimizes t K μ ω) (x y : Cell) :
    Walk ω (across x y) :=
  walk_any_of h.1.1 (walk_link ht h) x y

variable [Fintype X] [Fintype Y]

theorem match_config {σ τ : Config X} (h : countBits σ = countBits τ) :
    ∃ q : Equiv.Perm X, σ ∘ q = τ := by
  have hc (a : Bool) : Fintype.card {x // τ x = a} = Fintype.card {x // σ x = a} := by
    have hh (v : Config X) : countBits v = (Finset.univ.filter fun i => v i = true).card := by
      simp [countBits,deltaBit]
    rw [hh,hh] at h
    rw [Fintype.card_subtype,Fintype.card_subtype]
    cases a
    · have hb (v : Config X) : (Finset.univ.filter fun i => v i = false).card +
          (Finset.univ.filter fun i => v i = true).card = Fintype.card X := by
        simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => v i = false)
      have hs := hb σ
      have ht := hb τ
      omega
    · exact_mod_cast h.symm
  let e (a : Bool) : {x // τ x = a} ≃ {x // σ x = a} := Fintype.equivOfCardEq (hc a)
  exact ⟨Equiv.ofFiberEquiv e,funext (Equiv.ofFiberEquiv_map e)⟩

omit [Fintype X] [Fintype Y] in
theorem swap_glue [DecidableEq X] [DecidableEq Y] (f : X ↪ Y)
    (a : Config X) (u : Config (Exterior f)) (i j : X) :
    Diag.flip (f i) (f j) (glue f u a) = glue f u (a ∘ Equiv.swap i j) := by
  funext k
  by_cases he : k ∈ Set.range f
  · obtain ⟨k,rfl⟩ := he
    simp [Diag.flip,Equiv.swap_apply_def,f.injective.eq_iff,apply_ite a,apply_ite (glue f u a)]
  · have hi : k ≠ f i := by rintro rfl; exact he ⟨i,rfl⟩
    have hj : k ≠ f j := by rintro rfl; exact he ⟨j,rfl⟩
    change glue f u a (Equiv.swap _ _ k) = _
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    exact (glue_out f u a ⟨k,he⟩).trans (glue_out f u _ ⟨k,he⟩).symm

def Connects (f : X ↪ Cell) (a b : Config X) (T : PermSeq) :=
  ∀ᶠ L in atTop, ∀ (hi : Function.Injective (project L ∘ f)) u,
    T L (glue (reduction L f hi) u a) = glue (reduction L f hi) u b

theorem walk_config_of (h : Local ω) (hh : ∀ x y, Walk ω (across x y)) (f : X ↪ Cell)
    (a b : Config X) (hab : countBits a = countBits b) :
    ∃ T, Walk ω T ∧ Connects f a b T := by
  obtain ⟨q,rfl⟩ := match_config hab
  clear hab
  induction q using Equiv.Perm.swap_induction_on generalizing a with
  | one => exact ⟨_,walk_id h,Eventually.of_forall fun _ _ _ => rfl⟩
  | swap_mul q i j _ ih =>
    obtain ⟨T,hT,hc⟩ := ih (a ∘ Equiv.swap i j)
    refine ⟨_,Walk.trans h (hh (f i) (f j)) hT,?_⟩
    filter_upwards [hc] with L hl hi u
    rw [Equiv.trans_apply]
    have he : across (f i) (f j) L (glue (reduction L f hi) u a) =
        glue (reduction L f hi) u (a ∘ Equiv.swap i j) := swap_glue _ _ _ _ _
    rw [he]
    exact hl hi u

theorem walk_config (ht : 0 < t) (h : Minimizes t K μ ω) (f : X ↪ Cell)
    (a b : Config X) (hab : countBits a = countBits b) :
    ∃ T, Walk ω T ∧ Connects f a b T :=
  walk_config_of h.1.1 (walk_any ht h) f a b hab

theorem entry_pull {m : Table Y} (h : Rep m) (f : X ↪ Y) (a b : Config X) :
    Diag.entry (pull f m) a b = ∑ u, Diag.entry m (glue f u a) (glue f u b) := by
  obtain ⟨ψ,rfl⟩ := h
  simp only [Diag.entry,pull_apply,family,Finset.sum_apply,pure_slice f]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [pureMoments,ev,unit_action,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,slice]

end Switch

end XY.Square
