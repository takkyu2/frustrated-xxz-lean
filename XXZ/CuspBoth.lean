module

public import XXZ.CuspForward

/-!
# Combining the two occupation sectors after particle creation and annihilation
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

theorem complement (s : Series t K μ η) (j : Cell) (d : Bool) (v : Word Cell) :
    η (mask j d ++ v) + η (mask j (!d) ++ v) = η v := by
  have ht := tendsto_pi_nhds.mp s.tends
  refine tendsto_nhds_unique (((ht _).add (ht _)).congr fun n => ?_) (ht v)
  simp only [Box.state,inBox,pureMoments,relabel_append,wordOp_append,project_gate,
    ← ev_add,← add_mul,gate_sum,one_mul]

theorem reverse_duo (hl : Local η) (hn : i ≠ j) (d : Bool) :
    η (duo i j d) = η (duo j i d) :=
  hl.valid.swap (u:=[(i,d)]) (v:=[(j,d)]) (by simp [sites,hn])

theorem adjoint (hl : Local η) (hn : i ≠ j) (d : Bool) :
    η (duo j i (!d)) = conj (η (duo j i d)) := by
  rw [← hl.valid.conj,← reverse_duo hl hn]
  rfl

theorem same (s : Series t K μ η) (k i : Cell) (w : Word Cell) :
    η (duo k i false ++ w) = η (duo i k false ++ w) := by
  have h := tendsto_pi_nhds.mp s.tends
  refine tendsto_nhds_unique ((h _).congr fun n => ?_) (h _)
  simp only [Box.state,inBox,pureMoments,relabel_append,wordOp_append,project_duo]
  by_cases he : project (s.p n).L k = project (s.p n).L i
  · rw [he]
  · rw [ladder_commute he]

theorem via (s : Series t K μ η) (hl : Local η) (hn : i ≠ j) (hm : j ≠ k)
    (hz : η (mask j true ++ duo k i true) = 0) :
    η (mask j true ++ duo k i false) = 0 := by
  have he : η (duo i k false ++ mask j true) = 0 := by
    have ha := hl.valid.conj (mask j true ++ duo k i true)
    rw [hz,map_zero] at ha
    exact ha
  rw [hl.valid.swap (by simp [sites,mask,duo,hm,hn.symm]),
    same s]
  exact he

theorem propagate {s : Series t K (2*K) η} (hs : ∀ i, PureField (s.p i))
    (hr : Zone t K) (hk : 2*t ≤ K) (hl : Local η)
    (hn : i ≠ j) (b : Bool) (hz : η (duo j i false) = 0) :
    η (duo (j+step b) i false) = 0 := by
  have hy : η (duo j i true) = 0 := by
    simpa only [hz,map_zero,Bool.not_false] using adjoint hl hn false
  have hm : j ≠ j + step b := by simpa using (step_ne b).symm
  rw [← complement s j false,dropped hs hr hk b hz,zero_add]
  exact via s hl hn hm (dropped hs hr hk b hy)

end XY.Square.Cusp
