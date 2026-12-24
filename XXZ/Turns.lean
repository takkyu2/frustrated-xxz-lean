module

public import XXZ.MatchEnergy

/-!
# Transport of finite word patches under gauge rotations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r M R ε : ℝ}

variable {d : Bool}

variable {z : ℂ} {U V : Spot}


def factor (z : ℂ) := wordPhase (X := Cell) (fun _ => z)

inductive Turns (z : ℂ) : Spot → Spot → Prop
  | atom (u : Word Cell) : Turns z (atWord u) (factor z u • atWord u)
  | plus {A B U V : Spot} : Turns z A U → Turns z B V → Turns z (A+B) (U+V)
  | scale {A U : Spot} : Turns z A U → ∀ c : ℂ, Turns z (c • A) (c • U)

namespace Turns

theorem zero (z : ℂ) : Turns z 0 0 := by simpa using (atom (z := z) []).scale 0

theorem sub (h : Turns z A U) (k : Turns z B V) : Turns z (A-B) (U-V) := by
  simpa [sub_eq_add_neg] using h.plus (k.scale (-1))

theorem real (h : Turns z A U) (r : ℝ) : Turns z (r • A) (r • U) := by simpa using h.scale r

theorem product (h : Turns z A U) (k : Turns z B V) : Turns z (A*B) (U*V) := by
  induction h with
  | atom u =>
    induction k with
    | atom v =>
      rw [smul_mul_assoc,mul_smul_comm,smul_smul]
      simpa only [atWord_cat,factor,wordPhase,
        List.map_append,List.prod_append] using atom (z := z) (u++v)
    | plus _ _ ha hb => rw [mul_add,mul_add]; exact ha.plus hb
    | scale _ c ha => rw [mul_smul_comm,mul_smul_comm]; exact ha.scale _
  | plus _ _ ha hb => rw [add_mul,add_mul]; exact ha.plus hb
  | scale _ c ha => rw [smul_mul_assoc,smul_mul_assoc]; exact ha.scale _

theorem adj (h : Turns z A U) : Turns z (star A) (star U) := by
  induction h with
  | atom u =>
    have he : factor z (adjW u) = star (factor z u) := by
      induction u with
      | nil => simp [factor,wordPhase]
      | cons x u ih =>
        obtain ⟨i,b⟩ := x
        have hh : adjW ((i,b)::u) = adjW u ++ [(i,!b)] := by simp [adjW,flipW]
        rw [hh]
        cases b <;> simp [factor,wordPhase,mul_comm] at ih ⊢ <;> simp [ih]
    rw [star_smul,atWord_adj,← he]
    exact atom _
  | plus _ _ ha hb => rw [star_add,star_add]; exact ha.plus hb
  | scale _ c ha => rw [star_smul,star_smul]; exact ha.scale _

theorem sum {ι : Type} {F G : ι → Spot} (s : Finset ι)
    (h : ∀ i ∈ s, Turns z (F i) (G i)) : Turns z (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero z
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).plus (ih fun j hj => h j (mem_insert_of_mem hj))

theorem read (h : Turns z A U) (hz : ‖z‖ = 1) (hw : Minimizes t K μ ω) :
    measureAt t K μ (phase z ω) A = measureAt t K μ ω U := by
  suffices ∀ c : ℂ, measureAt t K μ (phase z ω) (c • A) = measureAt t K μ ω (c • U) by
    simpa using this 1
  induction h with
  | atom u =>
    intro c
    rw [smul_smul]
    change sensor t K μ _ (orbit _) = sensor t K μ _ (orbit _)
    rw [map_smul orbit,map_smul orbit,orbit_atWord,(sensor_spec (hw.phase hz)).2,(sensor_spec hw).2]
    simp [phase,rotate,factor,mul_assoc]
  | plus _ _ ha hb =>
    intro c
    rw [smul_add,smul_add,map_add,map_add,ha,hb]
  | scale _ c ha =>
    intro r
    rw [smul_smul,smul_smul]
    exact ha _

theorem single (z : ℂ) (u : Cell) (b : Bool) :
    Turns z (letter u b) (factor z [(u,b)] • letter u b) := by
  rw [letter_eq]; exact atom _

theorem exchange (u : Cell) :
    Turns Complex.I (exciter true u) (Complex.I • exciter false u) := by
  simpa [factor,wordPhase,exciter,smul_sub,sub_eq_add_neg] using
    (single Complex.I u false).plus (single Complex.I u true)

end Turns

end XY.Square.Pulse
