module

public import XXZ.Heisenberg

/-!
# Local spin rotations of infinite-volume states and bond expectations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Neel

open CellOrder Finset Matrix

variable {L : ℕ} {t K μ a b c d : ℝ} {ω η ξ : State} {x y : Cell}
  {w v : Word Cell} {z : ℂ}
variable {X : Type} [Fintype X] {m : Table X} {U : Op X}

theorem local_spin (hs : a^2+b^2=1) (h : Local ω) : Local (spin a b ω) := by
  intro Y _ f
  simp only [spin_relabel]
  exact spin_ensemble (h Y f) hs

theorem spin_period (hs : a^2+b^2=1) (h : Repeats L ω) : Repeats L (spin a b ω) := by
  refine ⟨local_spin hs h.1,?_⟩
  intro x w
  rw [spin_relabel,show (fun v => ω (relabel (((L+3) • x)+·) v)) = ω from funext (h.2 x)]

omit [Fintype X] in
theorem spin_mid (a b : ℝ) {m n k : Table X} (h : Mid m n k) :
    Mid (spin a b m) (spin a b n) (spin a b k) := by
  intro v
  induction v generalizing m n k with
  | nil => exact h []
  | cons z v ih =>
    have hh (p) : Mid (prependWord p m) (prependWord p n) (prependWord p k) :=
      fun w => h (p++w)
    obtain ⟨i,c⟩ := z
    rw [spin,spin,spin,ih (hh _),ih (hh _),ih h,ih (hh _)]
    ring

def exchange (ω : State) (x y : Cell) :=
  4 * (corr ω x y).re + 4 * joint ω x y - 2 * (corr ω x x).re - 2 * (corr ω y y).re

theorem exchange_read (h : Local ω) (f : X ↪ Cell) (i j : X) (hne : f i ≠ f j) :
    (moment (pull f ω) (interaction i j)).re = exchange ω (f i) (f j) + 1 := by
  have hm := h.valid.rep f
  have h0 : moment (pull f ω) (1 : Op X) = 1 := by
    rw [← wordOp_nil,hm.word]
    exact h.valid.unit
  have hn (i j) : moment (pull f ω) (ladder i true * ladder j false) = corr ω (f i) (f j) := by
    rw [← show hop i j = ladder i true * ladder j false from rfl,← hop_word,hm.word]
    rfl
  have hp : (moment (pull f ω) (ladder i false * ladder j true)).re = (corr ω (f i) (f j)).re := by
    rw [← show wordOp [(i,false),(j,true)] = ladder i false * ladder j true by simp,hm.word]
    exact local_holes_pair h hne
  have hh : (moment (pull f ω) (hop i i * hop j j)).re = joint ω (f i) (f j) := by
    rw [← joint_word,hm.word]
    rfl
  rw [interaction_eq,show (4:ℕ) = 2+2 by decide,add_smul]
  simp only [two_smul,moment_add,moment_sub,h0,Complex.add_re,Complex.sub_re,
    hn,hp,hh,Complex.one_re,exchange]
  change ∀ i j, moment (pull f ω) (hop i j) = corr ω (f i) (f j) at hn
  rw [hn,hn]
  ring

theorem exchange_spin (hs : a^2+b^2=1) (hw : Local ω) (he : x ≠ y) :
    exchange (spin a b ω) x y = exchange ω x y := by
  let F : Finset Cell := {x,y}
  let i : F := ⟨x,by simp [F]⟩
  let j : F := ⟨y,by simp [F]⟩
  let f := inPatch F
  have hp : pull f (spin a b ω) = spin a b (pull f ω) := by
    funext w
    exact spin_relabel ..
  have hh := exchange_read (local_spin hs hw) f i j he
  rw [hp,invariant_pair (m := pull f ω) hs (hw _ f),exchange_read hw f i j he] at hh
  exact (add_right_cancel hh).symm

end Neel

end XY.Square
