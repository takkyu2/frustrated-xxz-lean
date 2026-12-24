module

public import XXZ.Marginal

/-!
# Kinetic bound from the four neighbours of an empty site
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

open Diag

variable {ω : State}

theorem joint_symm (h : Local ω) (x y : Cell) : joint ω x y = joint ω y x := by
  let F : Finset Cell := {x,y}
  let i : F := ⟨x,by simp [F]⟩
  let j : F := ⟨y,by simp [F]⟩
  have hm := h.valid.rep (inPatch F)
  have hi := hm.word [(i,true),(i,false),(j,true),(j,false)]
  rw [joint_word,occupation_commute,← joint_word,hm.word] at hi
  exact congrArg Complex.re hi.symm

theorem hard_iff : HardSquare ω ↔ TI ω ∧ pairs ω = 0 := by
  constructor
  · rintro ⟨h,hj⟩
    have he (a) : joint ω 0 (step a) = 0 := by simpa using hj 0 a
    exact ⟨h,by simp [pairs,he]⟩
  rintro ⟨h,hj⟩
  refine ⟨h,fun x a => ?_⟩
  rw [joint_shift h]
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => (joint_bounds h (step_ne a)).1)).mp hj _ (Finset.mem_univ _)

theorem HardSquare.density_le (h : HardSquare ω) : rho ω ≤ 1/2 := by
  have he := (joint_all h.1 0 (0+step false)).2.2
  rw [h.2] at he
  linarith

theorem HardSquare.defect_nonneg (h : HardSquare ω) : 0 ≤ defect ω :=
  sub_nonneg.mpr h.density_le

theorem pull_shift {X : Type} (h : TI ω) (f : X ↪ Cell) (x : Cell) :
    pull (f.trans (Equiv.addLeft x).toEmbedding) ω = pull f ω := by
  funext w
  rw [pull,pull]
  have he := h.2 x (relabel f w)
  rw [relabel_comp] at he
  exact he

namespace Star

abbrev Direction := Bool × Bool
abbrev Sites := Option Direction

def offset (d : Direction) : Cell := if d.2 then step d.1 else -step d.1

def loc : Sites → Cell
  | none => 0
  | some d => offset d

theorem loc_injective : Function.Injective loc := by
  rintro (_|⟨_|_,_|_⟩) (_|⟨_|_,_|_⟩) <;> simp [loc,offset,step,Prod.ext_iff]

def here : Sites ↪ Cell := ⟨loc,loc_injective⟩

def near (x : Cell) : Sites ↪ Cell := here.trans (Equiv.addLeft x).toEmbedding

theorem joint_zero (h : HardSquare ω) (x : Cell) (d : Direction) :
    joint ω x (x+offset d) = 0 := by
  rcases d with ⟨k,_|_⟩
  · rw [joint_symm h.1.1]
    simpa [offset] using h.2 (x + -step k) k
  exact h.2 _ _

def free (d : Direction) (σ : Config Sites) : ℝ :=
  if σ none = false ∧ σ (some d) = false then 1 else 0

def Active (d : Direction) (σ : Config Sites) : Prop :=
  σ none = false ∧ σ (some d) = true ∧ ∀ e, e ≠ d → σ (some e) = false

def active (d : Direction) (σ : Config Sites) : ℝ := if Active d σ then 1 else 0

theorem nn (d) (σ) : 0 ≤ active d σ := by unfold active; split <;> simp

theorem count (σ : Config Sites) : 3 * ∑ d, active d σ ≤ ∑ d, free d σ := by
  by_cases h : ∃ d, Active d σ
  · obtain ⟨d,hd⟩ := h
    have he (e : Direction) : active e σ = if e = d then 1 else 0 := by
      by_cases hi : e = d
      · subst e; simp [active,hd]
      have hn : ¬ Active e σ := fun hk => Bool.false_ne_true ((hd.2.2 _ hi).symm.trans hk.2.1)
      simp [active,hi,hn]
    have hf (e : Direction) : free e σ = 1 - (if e = d then 1 else 0) := by
      by_cases hi : e = d
      · subst e; simp [free,hd.2.1]
      simp [free,hd.1,hd.2.2 _ hi,hi]
    rw [show (∑ d, active d σ) = 1 by simp [he]]
    norm_num [hf,Finset.sum_sub_distrib,Direction]
  push Not at h
  rw [show (∑ d, active d σ) = 0 by simp [active,h],mul_zero]
  exact Finset.sum_nonneg fun _ _ => by unfold free; split <;> simp

theorem free_mean (h : HardSquare ω) (d : Direction) :
    mean (pull here ω) (free d) = 2 * defect ω := by
  let m := pull here ω
  have hm := h.1.1.valid.rep here
  have he : free d = fun σ : Config Sites =>
      1 - (if σ none then 1 else 0) - (if σ (some d) then 1 else 0) +
        (if σ none ∧ σ (some d) then 1 else 0) := by
    funext σ
    cases h₀ : σ none <;> cases h₁ : σ (some d) <;> norm_num [free,h₀,h₁]
  have hp (i) : pair m i i = rho ω := diag_pair h.1 (here i)
  have hj : joint m none (some d) = 0 := by
    change joint ω 0 (offset d) = 0
    simpa using joint_zero h 0 d
  change mean m (free d) = _
  rw [he,mean_add,mean_sub,mean_sub,mean_const (show m ∈ ensembles Sites from h.1.1 _ here),mean_num hm,mean_num hm,
    mean_joint hm,hp,hp,hj,defect]
  ring

theorem active_bound (h : HardSquare ω) :
    3 * ∑ d, mean (pull here ω) (active d) ≤ 8 * defect ω := by
  have hm := h.1.1.valid.rep here
  have he := mean_le hm (fun σ _ => count σ)
  rw [mean_mul,mean_sum _ active,mean_sum _ free] at he
  simp only [free_mean h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  rw [show Fintype.card Direction = 4 by decide] at he
  norm_num at he
  linarith only [he]

variable {X : Type} [Fintype X] [DecidableEq X]

theorem active_if (h : HardSquare ω) (f : X ↪ Cell) (i : Sites ↪ X) (u : Cell)
    (he : i.trans f = near u) (d : Direction) (σ : Config X)
    (hemp : σ (i none) = false) (hocc : σ (i (some d)) = true)
    (hp : 0 < Diag.prob (pull f ω) (Diag.flip (i none) (i (some d)) σ)) :
    active d (σ ∘ i) = 1 := by
  have hactive : Active d (σ ∘ i) := by
    refine ⟨hemp,hocc,?_⟩
    intro e hen
    have hj : joint (pull f ω) (i none) (i (some e)) = 0 := by
      change joint ω ((i.trans f) none) ((i.trans f) (some e)) = 0
      rw [he]
      simpa [near,here,loc] using joint_zero h u e
    have hh := forced (h.1.1.valid.rep f) _ hp hj
    have hn : i (some e) ≠ i (some d) := fun h => hen (Option.some.inj (i.injective h))
    have h0 : i (some e) ≠ i none := fun h => Option.some_ne_none e (i.injective h)
    simpa [Diag.flip,Equiv.swap_apply_of_ne_of_ne h0 hn,hocc] using hh
  simp [active,hactive]

theorem edge (h : HardSquare ω) (k : Bool) :
    2 * pair ω 0 (step k) ≤ mean (pull here ω) (active (k,true)) +
      mean (pull here ω) (active (k,false)) := by
  obtain ⟨F,i,j,hi,hj⟩ := pick_union (near 0) (near (step k))
  let f := inPatch F
  have hx (s : Sites) : f (i s) = loc s := by
    simpa [f,near,here] using congrArg (fun a : Sites ↪ Cell => a s) hi
  have hy (s : Sites) : f (j s) = step k + loc s := by
    exact congrArg (fun a : Sites ↪ Cell => a s) hj
  have he : i (some (k,true)) = j none := by
    apply f.injective
    rw [hx,hy]
    simp [loc,offset]
  have ho : j (some (k,false)) = i none := by
    apply f.injective
    rw [hx,hy]
    simp [loc,offset]
  have hn : i none ≠ j none := by
    rw [← he]
    exact i.injective.ne (by simp)
  let m := pull f ω
  have hm := h.1.1.valid.rep f
  have hm₁ : pull i m = pull here ω := by
    rw [show pull i m = pull (i.trans f) ω from pull_comp i f ω,hi]
    exact pull_shift h.1 here 0
  have hm₂ : pull j m = pull here ω := by
    rw [show pull j m = pull (j.trans f) ω from pull_comp j f ω,hj]
    exact pull_shift h.1 here (step k)
  have hp : pair m (i none) (j none) = pair ω 0 (step k) := by
    change pair ω (f (i none)) (f (j none)) = _
    rw [hx,hy]
    simp [loc]
  rw [← hp]
  nth_rw 1 [← hm₁]
  rw [← hm₂,mean_pull hm,mean_pull hm,← mean_add]
  refine edge_bound hm hn _ (fun _ => add_nonneg (nn _ _) (nn _ _)) ?_
  intro σ _ ht hb
  cases hx' : σ (i none) <;> cases hy' : σ (j none)
  · exact (hb (hx'.trans hy'.symm)).elim
  · have ha := active_if h f i 0 hi (k,true) σ hx' (by rw [he,hy']) (by rwa [he])
    rw [ha]
    exact le_add_of_nonneg_right (nn _ _)
  · have ha := active_if h f j (step k) hj (k,false) σ hy' (by rw [ho,hx']) (by
      rw [ho]
      simpa [Diag.flip,Equiv.swap_comm (j none) (i none)] using ht)
    rw [ha]
    exact le_add_of_nonneg_left (nn _ _)
  exact (hb (hx'.trans hy'.symm)).elim

end Star

theorem HardSquare.kinetic_bound (h : HardSquare ω) : kinetic ω ≤ 8/3 * defect ω := by
  have he : kinetic ω ≤ ∑ d, mean (pull Star.here ω) (Star.active d) := by
    rw [kinetic,Finset.mul_sum,Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun a _ => by rw [Fintype.sum_bool]; exact Star.edge h a
  linarith only [he,Star.active_bound h]

end XY.Square
