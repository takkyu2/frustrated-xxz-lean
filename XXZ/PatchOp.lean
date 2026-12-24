module

public import XXZ.Range

/-!
# Finite word patches on all translated periodic boxes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


abbrev Spot := (L : ℕ) → Site L → Op (Site L)

open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B C : Spot} {G : BulkOp}

def letter (u : Cell) (b : Bool) : Spot := fun L x => ladder (shiftMap L x u) b

def atWord (u : Word Cell) : Spot := fun _ x => atSite x u

def spread (f : Mask) : Spot →ₗ[ℂ] BulkOp where
  toFun A := fun L => ∑ x, (f L x : ℂ) • A L x
  map_add' := by intros; ext1; simp [smul_add,sum_add_distrib]
  map_smul' := by
    intro z A
    funext L
    simp [smul_sum,smul_comm z]

def orbit : Spot →ₗ[ℂ] BulkOp := spread (fun _ _ => 1)

def localMean (w : Observer) : Spot →ₗ[ℝ] ℝ :=
  w.comp (orbit.restrictScalars ℝ)

theorem orbit_eq (A : Spot) (L : ℕ) : orbit A L = ∑ x, A L x := by simp [orbit,spread]

theorem orbit_atWord (u : Word Cell) : orbit (atWord u) = flat u := rfl

theorem atWord_cat (u v : Word Cell) : atWord (u++v) = atWord u * atWord v := by
  funext L x
  exact Expansion.append _ _ _

theorem atWord_step (u : Cell) (b : Bool) (v : Word Cell) :
    atWord ((u,b)::v) = letter u b * atWord v := rfl

theorem atWord_one : atWord [] = 1 := rfl

theorem letter_eq (u : Cell) (b : Bool) : letter u b = atWord [(u,b)] := by
  rw [atWord_step,atWord_one,mul_one]

theorem atWord_adj (u : Word Cell) : star (atWord u) = atWord (adjW u) := by
  funext L x
  simp [atWord,atSite,relabel_adjW,word_adjW,star_eq_conjTranspose]

inductive PatchOp : Spot → Prop
  | atom (u : Word Cell) : PatchOp (atWord u)
  | plus {A B : Spot} : PatchOp A → PatchOp B → PatchOp (A+B)
  | scale {A : Spot} : PatchOp A → ∀ z : ℂ, PatchOp (z • A)

namespace PatchOp

theorem one : PatchOp 1 := atom []

theorem zero : PatchOp 0 := by simpa using one.scale 0

theorem neg (h : PatchOp A) : PatchOp (-A) := by simpa using h.scale (-1)

theorem sub (h : PatchOp A) (k : PatchOp B) : PatchOp (A-B) := by
  rw [sub_eq_add_neg]
  exact h.plus k.neg

theorem real (h : PatchOp A) (r : ℝ) : PatchOp (r • A) := by simpa using h.scale r

theorem single (u : Cell) (b : Bool) : PatchOp (letter u b) := by rw [letter_eq]; exact atom _

theorem sum {ι : Type} {F : ι → Spot} (s : Finset ι) (h : ∀ i ∈ s, PatchOp (F i)) :
    PatchOp (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).plus (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem adj (h : PatchOp A) : PatchOp (star A) := by
  induction h with
  | atom u => rw [atWord_adj]; exact atom _
  | plus _ _ ha hb => rw [star_add]; exact ha.plus hb
  | scale _ z ha => rw [star_smul]; exact ha.scale _

theorem times (h : PatchOp A) (k : PatchOp B) : PatchOp (A*B) := by
  induction h with
  | atom u =>
    induction k with
    | atom v => rw [← atWord_cat]; exact atom _
    | plus _ _ ha hb => rw [mul_add]; exact ha.plus hb
    | scale _ z ha => rw [mul_smul_comm]; exact ha.scale _
  | plus _ _ ha hb => rw [add_mul]; exact ha.plus hb
  | scale _ z ha => rw [smul_mul_assoc]; exact ha.scale _

theorem extensive (h : PatchOp A) : LocalSum (orbit A) := by
  induction h with
  | atom u => exact flat_all _
  | plus _ _ ha hb => rw [map_add]; exact ha.add hb
  | scale _ z ha => rw [map_smul]; exact ha.scale _

theorem read (h : PatchOp A) : ∃ f : State → ℝ, Continuous f ∧
    ∀ w ω, Tracks w ω → localMean w A = f ω := by
  suffices ∀ z : ℂ, ∃ f : State → ℝ, Continuous f ∧
      ∀ w ω, Tracks w ω → w (z • orbit A) = f ω by
    simpa [localMean] using this 1
  induction h with
  | atom u => exact fun z => ⟨fun ω => (z * ω u).re,by fun_prop,fun _ _ h => h z u⟩
  | plus _ _ ha hb =>
    intro z
    obtain ⟨f,hf,he⟩ := ha z
    obtain ⟨g,hg,hh⟩ := hb z
    exact ⟨_,hf.add hg,fun w ω h => by rw [map_add,smul_add,map_add,he w ω h,hh w ω h,Pi.add_apply]⟩
  | scale _ z ha =>
    intro r
    simpa only [map_smul,smul_smul] using ha (r*z)

end PatchOp

end XY.Square.Pulse
