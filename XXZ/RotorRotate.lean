module

public import XXZ.RotorMeasure

/-!
# Two changes of axis for the bipartite circuit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.RotorBox

open Finset Matrix

variable {X : Type} [Fintype X] {L : ℕ} {t K x y z : ℝ} {ψ : Wave (Site L)}

theorem ev_gate (U A : Op X) (φ : Wave X) : ev (U *ᵥ φ) A = ev φ (act U A) := ev_post _ _ _

theorem Read.turn {φ : Wave X} {i j : X} {U : Op X} (hu : Tilt U 0 1)
    (h : Read φ i j x y z) : Read (U *ᵥ φ) i j z y x := by
  unfold Read
  simp only [ev_gate,hu.unit.act_mul,hu.xx,hu.yy,hu.zz,
    Complex.ofReal_zero,Complex.ofReal_one,zero_smul,one_smul,zero_add,zero_sub,
    neg_mul,mul_neg,neg_neg,h.1,h.2.1,h.2.2,and_self]

theorem half_turn [DecidableEq X] (F : Finset X) : ∃ U : Op X, IsGate U ∧
    (∀ x, act U (pauliX x) = pauliX x) ∧
    (∀ x, act U (skewY x) = if x ∈ F then -skewY x else skewY x) ∧
    ∀ x, act U (pauliZ x) = if x ∈ F then -pauliZ x else pauliZ x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨1,by simp [IsGate],by simp [act],by simp [act],by simp [act]⟩
  | @insert i F hi ih =>
    obtain ⟨U,hu,hx,hy,hz⟩ := ih
    have hg : IsGate (pauliX i) := by rw [IsGate,x_adj,x_square]
    have hn {A : Op X} (ha : Anti A (pauliX i)) : act (pauliX i) A = -A := by
      rw [act,x_adj,show pauliX i * A = _ from ha.symm,neg_mul,mul_assoc,x_square,mul_one]
    have hm (A : Op X) : act U (-A) = -act U A := by simp [act]
    refine ⟨_,hg.mul hu,fun x => ?_,fun x => ?_,fun x => ?_⟩
    · rw [act_comp,hg.fixed (x_x ..),hx]
    · rw [act_comp]
      by_cases he : x = i
      · subst x
        rw [hn (anti_yx _),hm,hy]
        simp [hi]
      rw [hg.fixed ((x_y (Ne.symm he)).symm),hy]
      simp [he]
    · rw [act_comp]
      by_cases he : x = i
      · subst x
        rw [hn (anti_zx _),hm,hz]
        simp [hi]
      rw [hg.fixed (z_x he),hz]
      simp [he]

theorem planes (h : Sample ψ x y z) : ∃ φ : Wave (Site L), Sample φ z y x := by
  obtain ⟨U,hu⟩ := Tilt.exists_unit (Site L) (c := 0) (s := 1) le_rfl (by norm_num)
  exact ⟨_,(act_norm hu.unit ψ).trans h.1,fun e => (h.2 e).turn hu⟩

theorem sublattice (h : Sample ψ x y z) (ho : 2 ∣ L+3) :
    ∃ φ : Wave (Site L), Sample φ x (-y) (-z) := by
  let F := univ.filter fun i : Site L => shade ho i = 0
  obtain ⟨U,hu,ha,hb,hc⟩ := half_turn F
  refine ⟨U *ᵥ ψ,(act_norm hu ψ).trans h.1,fun e => ?_⟩
  have hh : e.1 ∈ F ↔ tip e ∉ F := by
    simp only [F,mem_filter,mem_univ,true_and,shade_tip]
    exact (show ∀ i : ZMod 2, i = 0 ↔ ¬i+1=0 by decide) _
  obtain ⟨hx,hy,hz⟩ := h.2 e
  by_cases hm : e.1 ∈ F
  · simp only [Read,ev_gate,hu.act_mul,ha,hb,hc,hm,hh.mp hm,ite_false,ite_true,
      neg_mul,ev_neg,Complex.ofReal_neg,hx,hy,hz,and_self]
  · have ht : tip e ∈ F := by tauto
    simp only [Read,ev_gate,hu.act_mul,ha,hb,hc,hm,ht,ite_false,ite_true,
      mul_neg,ev_neg,Complex.ofReal_neg,hx,hy,hz,and_self]

theorem rotor (r : Rotor) (ho : 2 ∣ L+3) :
    ∃ ψ : Wave (Site L), Sample ψ (-r.sin*r.cos^3) (-r.sin*r.cos^3) (r.cos^6) := by
  let g := chess ho
  let ψ := g.circuit.state r univ
  refine ⟨ψ,g.circuit.state_unit r _,?_⟩
  intro e
  have he : Read ψ (g.src e) (g.dst e) (-r.sin*r.cos^3) (-r.sin*r.cos^3) (r.cos^6) := by
    unfold Read
    push_cast
    exact ⟨(chess_regular ho).xx_mean r e,(chess_regular ho).yy_mean r e,(chess_regular ho).zz_mean r e⟩
  change Read ψ ((chess ho).src e) ((chess ho).dst e) _ _ _ at he
  rcases chess_ends ho e with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at he
  · exact he
  exact he.swap

end XY.Square.RotorBox
