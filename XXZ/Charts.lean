module

public import XXZ.Checkerboard
public import XXZ.Vacuum
public import XXZ.HardModel

/-!
# Consistent finite restrictions and the two perfect checkerboards
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

variable {X Y Z : Type}

/-- Local moment tables with arbitrary finite coordinate labels. -/
structure Restrictions (Z : Type) where
  atSites : ∀ {X : Type} [Fintype X], (X ↪ Z) → Table X
  valid : ∀ {X : Type} [Fintype X] (f : X ↪ Z), atSites f ∈ ensembles X
  consistent : ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X ↪ Y) (g : Y ↪ Z) (w : Word X),
    atSites g (relabel f w) = atSites (f.trans g) w

theorem inject_relabel (f : X ↪ Y) : Function.Injective (relabel f) := by
  have hi : Function.Injective (fun p : X × Bool => (f p.1,p.2)) := by
    intro p q he
    exact Prod.ext (f.injective (congrArg Prod.fst he)) (congrArg (fun t : Y × Bool => t.2) he)
  exact List.map_injective_iff.mpr hi

namespace Restrictions

variable (r : Restrictions Z)

def assemble (w : Word Z) : ℂ :=
  r.atSites (inPatch (sites w)) (local_word (w := w) (Finset.Subset.refl _)).choose

theorem equal [Fintype X] [Fintype Y] (f : X ↪ Z) (g : Y ↪ Z)
    (u : Word X) (v : Word Y) (he : relabel f u = relabel g v) :
    r.atSites f u = r.atSites g v := by
  obtain ⟨F,i,j,hi,hj⟩ := pick_union f g
  have hh : relabel i u = relabel j v := by
    apply inject_relabel (inPatch F)
    simp only [relabel_comp]
    rw [← hi,← hj] at he
    exact he
  rw [← hi,← hj,← r.consistent,← r.consistent,hh]

theorem value [Fintype X] (f : X ↪ Z) (w : Word X) :
    r.assemble (relabel f w) = r.atSites f w :=
  r.equal _ _ _ _ (local_word (w := relabel f w) (Finset.Subset.refl _)).choose_spec

theorem isValid : Valid r.assemble := by
  intro X _ f
  simp only [value]
  exact r.valid f

end Restrictions

def dirac [Fintype X] (σ : Config X) : Wave X := Pi.single σ 1

theorem mass_dirac [Fintype X] (σ : Config X) : mass (dirac σ) = 1 := by
  rw [mass,Finset.sum_eq_single σ]
  · simp [dirac]
  · intro τ _ hn; simp [dirac,hn]
  · simp

theorem ev_dirac [Fintype X] (σ : Config X) (A : Op X) :
    ev (dirac σ) A = A σ σ := by
  rw [supported_ev _ σ (by intro τ h; simp [dirac,h]),mass_dirac,Complex.ofReal_one,one_mul]

def occupied (σ : Config Z) : Restrictions Z where
  atSites f w := wordOp w (σ ∘ f) (σ ∘ f)
  valid f := by
    have he := pure_ensemble (mass_dirac (σ ∘ f))
    convert he using 1
    funext w
    exact (ev_dirac (σ ∘ f) (wordOp w)).symm
  consistent := by
    intro X Y _ _ f g w
    rw [← extend_word]
    simp only [extendOp,Matrix.of_apply,ite_true]
    rfl

def classicalState (σ : Config Z) : Table Z := (occupied σ).assemble

theorem classical_value [Fintype X] (σ : Config Z) (f : X ↪ Z) (w : Word X) :
    classicalState σ (relabel f w) = wordOp w (σ ∘ f) (σ ∘ f) :=
  (occupied σ).value f w

theorem classical_shift (σ : Config Z) (e : Z ↪ Z) (w : Word Z) :
    classicalState σ (relabel e w) = classicalState (σ ∘ e) w := by
  obtain ⟨v,hv⟩ := local_word (w := w) (Finset.Subset.refl _)
  rw [← hv,relabel_comp]
  change classicalState σ (relabel ((inPatch (sites w)).trans e) v) = _
  rw [classical_value,classical_value]
  rfl

theorem hop_diagonal [Fintype X] (σ : Config X) (x y : X) :
    (hop x y σ σ).re = if x = y ∧ σ x then 1 else 0 := by
  have he : (hop x y *ᵥ Pi.single σ 1) σ = hop x y σ σ := by simp [Matrix.mulVec_single]
  rw [← he]
  by_cases hn : x = y
  · subst y
    rw [number_action]
    cases σ x <;> simp
  rw [hop_action hn]
  split
  · rename_i h
    have hi : σ ∘ Equiv.swap x y ≠ σ := by
      intro heq
      have heq' := congrFun heq x
      simp [h.1,h.2] at heq'
    simp [hi,hn]
  simp [hn]

theorem classical_pair (σ : Config Z) (x y : Z) :
    pair (classicalState σ) x y = if x = y ∧ σ x then 1 else 0 := by
  let F : Finset Z := {x,y}
  let i : F := ⟨x,by simp [F]⟩
  let j : F := ⟨y,by simp [F]⟩
  let f := inPatch F
  change (classicalState σ (relabel f [(i,true),(j,false)])).re = _
  rw [classical_value,hop_word,hop_diagonal]
  have he : i = j ↔ x = y := Subtype.ext_iff
  simp only [he]
  rfl

theorem classical_joint (σ : Config Z) (x y : Z) :
    joint (classicalState σ) x y = if σ x ∧ σ y then 1 else 0 := by
  let F : Finset Z := {x,y}
  let i : F := ⟨x,by simp [F]⟩
  let j : F := ⟨y,by simp [F]⟩
  let f := inPatch F
  change (classicalState σ (relabel f [(i,true),(i,false),(j,true),(j,false)])).re = _
  rw [classical_value,joint_word]
  have he : (hop i i * hop j j) (σ ∘ f) (σ ∘ f) =
      if σ x ∧ σ y then 1 else 0 := by
    simpa [Matrix.mulVec_single,i,j,f,inPatch] using
      occupation_action i j (Pi.single (σ ∘ f) 1) (σ ∘ f)
  rw [he]
  change (if σ x ∧ σ y then (1:ℂ) else 0).re = _
  split <;> simp

def board (r : ℝ) : Config Cell := fun x => decide (stagger x = r)

def cbState : State :=
  (1/2 : ℝ) • classicalState (board 1) + (1/2 : ℝ) • classicalState (board (-1))

def emptyState : State := classicalState (vacant Cell)

theorem empty_state : HardSquare emptyState := by
  refine ⟨⟨(occupied (vacant Cell)).isValid,fun x w =>
    classical_shift (vacant Cell) (Equiv.addLeft x).toEmbedding w⟩,?_⟩
  intro x a
  simp [emptyState,classical_joint,vacant]

theorem empty_density : rho emptyState = 0 := by
  change pair emptyState 0 0 = 0
  simp [emptyState,classical_pair,vacant]

theorem empty_kinetic : kinetic emptyState = 0 := by
  simp [kinetic,empty_corr empty_state.1 empty_density]

theorem cb_invariant : TI cbState := by
  constructor
  · exact valid_convex (occupied (board 1)).isValid (occupied (board (-1))).isValid
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  intro x w
  let e := (Equiv.addLeft x).toEmbedding
  have he (r : ℝ) : board r ∘ e = board (stagger x * r) := by
    funext y
    have hi : stagger x * stagger y = r ↔ stagger y = stagger x * r := by
      constructor
      · intro h
        rw [← h,← mul_assoc,stagger_unit,one_mul]
      · intro h
        rw [h,← mul_assoc,stagger_unit,one_mul]
    simp [board,e,stagger_add,hi]
  change cbState (relabel e w) = _
  simp only [cbState,Pi.add_apply,Pi.smul_apply,classical_shift,he]
  rcases mul_self_eq_one_iff.mp (stagger_unit x) with hx|hx <;> simp [hx,add_comm]

theorem cb_density : rho cbState = 1/2 := by
  change pair cbState 0 0 = _
  rw [cbState,re_pair_mix,classical_pair,classical_pair]
  norm_num [board]

theorem cb_kinetic : kinetic cbState = 0 := by
  have he (a : Bool) : (corr cbState 0 (step a)).re = 0 := by
    change pair cbState 0 (step a) = _
    rw [cbState,re_pair_mix,classical_pair,classical_pair]
    simp [step_ne]
  simp [kinetic,he]

theorem joint_mix (ω η : State) (a b : ℝ) (x y : Cell) :
    joint (a • ω + b • η) x y = a * joint ω x y + b * joint η x y := by
  simp [joint]

theorem cb_hard : HardSquare cbState := by
  refine ⟨cb_invariant,?_⟩
  intro x a
  rw [cbState,joint_mix,classical_joint,classical_joint]
  rcases mul_self_eq_one_iff.mp (stagger_unit x) with hx|hx <;>
    norm_num [board,stagger_add,hx]

theorem cb_checker (x y : Cell) : checkerCorr cbState x y = 1/4 := by
  rw [checker_formula cb_invariant,cb_density,cbState,joint_mix,classical_joint,classical_joint]
  rcases mul_self_eq_one_iff.mp (stagger_unit x) with hx|hx <;>
    rcases mul_self_eq_one_iff.mp (stagger_unit y) with hy|hy <;> norm_num [board,hx,hy]

theorem cb_order : bz cbState = 1/4 := by
  have he := (checker_kernel cb_invariant).limit (fun x => (checker_bound cb_invariant _ x).trans
    (by norm_num))
  have hc : checker cbState = fun _ => 1/4 := funext (cb_checker 0)
  rw [checker_weight cb_invariant] at he
  simp only [hc,sample_const] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

end XY.Square
