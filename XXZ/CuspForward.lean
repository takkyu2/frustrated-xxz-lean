module

public import XXZ.CuspAction

/-!
# The local derivative dominates each allowed move of an annihilation or creation operator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset Matrix NormedSpace Selection Pulse.Iso
open scoped ComplexOrder Matrix.Norms.Operator

variable {t K μ h β E : ℝ} {L : ℕ} {η : State}
  {q : Box t K μ} {s : Series t K μ η} {X : Type} [Fintype X]
  {A B : Op X} {i j k : Cell} {d b : Bool}

open Expansion

theorem lower (q : Box t K (2*K)) (ht : 0 < t) (hk : 2*t ≤ K) (i j : Cell) (b d : Bool) :
    (t:ℂ) * q.state (mask j d ++ duo (j+step b) i d) ≤
    -Expansion.layer (field t K (2*K) 0) (fun w => q.state (mask j d ++ w)) (duo j i d) := by
  let x := project q.L j
  let y := x + project q.L (step b)
  let z := project q.L i
  have hv := value q (compose (compose
    (show Bright (gate x d) from compose (ladder_nn _ _) (ladder_nn _ _))
    (isolate ht hk x b d)) (compose (ladder_nn x d) (ladder_nn z d)))
  rw [mul_sub,sub_mul,ev_sub,Matrix.mul_smul,Matrix.smul_mul,ev_smul,
    move (neighbor_ne q.L x b),sub_nonneg] at hv
  rw [forward,Box.state,inBox,pureMoments,relabel_append,wordOp_append,project_gate,
    project_duo,project_add]
  exact hv

theorem word_pos (s : Series t K μ η) (w : Word Cell) : 0 ≤ η w :=
  ge_of_tendsto' (tendsto_pi_nhds.mp s.tends w) fun m =>
    value (s.p m) (words (relabel (project (s.p m).L) w))

theorem dropped {s : Series t K (2*K) η} (hs : ∀ i, PureField (s.p i))
    (hr : Zone t K) (hk : 2*t ≤ K) (b : Bool) (hz : η (duo j i d) = 0) :
    η (mask j d ++ duo (j+step b) i d) = 0 := by
  let w := mask j d ++ duo (j+step b) i d
  let C := field t K (2*K) 0
  let F (ξ : State) := fun u => ξ (mask j d ++ u)
  have hc : Continuous F := continuous_pi fun u => continuous_apply _
  have hu := tendsto_pi_nhds.mp
    (((continuous_layer (C:=fun _ : State => C) continuous_const hc).tendsto η).comp s.tends)
    (duo j i d)
  have hh : (t:ℂ) * η w ≤ -Expansion.layer C (F η) (duo j i d) :=
    le_of_tendsto_of_tendsto' ((tendsto_pi_nhds.mp s.tends w).const_mul (t:ℂ)) hu.neg
      (fun m => lower (s.p m) hr.pos hk i j b d)
  have he : Expansion.layer C (F η) (duo j i d) = 0 := vanish hs hr hk j d hz
  rw [he,neg_zero] at hh
  have he' := le_antisymm hh (mul_nonneg (Facet.ofReal_nn hr.pos.le) (word_pos s w))
  exact (mul_eq_zero.mp he').resolve_left (Complex.ofReal_ne_zero.mpr hr.pos.ne')

end XY.Square.Cusp
