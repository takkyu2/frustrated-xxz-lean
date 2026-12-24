module

public import XXZ.CuspHeat

/-!
# A zero word costs no imaginary-time amplitude on either occupation sector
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

def mask (j : Cell) (d : Bool) : Word Cell := [(j,!d),(j,d)]

def gate (x : X) (d : Bool) := ladder x (!d) * ladder x d

theorem gate_sum (x : X) (d : Bool) : gate x d + gate x (!d) = 1 := by
  cases d
  · rw [add_comm]; exact anti_commute x
  · exact anti_commute x

theorem project_gate (L : ℕ) (j : Cell) (d : Bool) :
    wordOp (relabel (project L) (mask j d)) = gate (project L j) d := by
  simp [mask,relabel,gate]

theorem split (hq : PureField q) (hr : Zone t K) (hp : 0 ≤ β) (j : Cell) (d : Bool)
    (v : Word Cell) :
    Time.pair q (mask j d) β v + Time.pair q (mask j (!d)) β v = q.state v := by
  simp only [Time.pair,Upper.Generating.channel,project_gate,← ev_add,← add_mul,
    gate_sum,one_mul,(hq.flow hr hp).left]
  rfl

open Time Expansion

theorem vanish {s : Series t K (2*K) η} (hs : ∀ i, PureField (s.p i))
    (hr : Zone t K) (hk : 2*t ≤ K) (j : Cell) (d : Bool) {v : Word Cell} (hz : η v = 0) :
    Expansion.layer (field t K (2*K) 0) (fun w => η (mask j d ++ w)) v = 0 := by
  obtain ⟨P,hp,hm⟩ := Time.orbit hs hr
  have ho (β : ℝ) (hb : 0 ≤ β) : P (mask j d) β v = 0 := by
    have hn (b) : 0 ≤ P (mask j b) β v :=
      ge_of_tendsto' (hm _ _ _ hb) (fun i => pair_nn (hs i) hr.pos hk hb _ _)
    have he : P (mask j d) β v + P (mask j (!d)) β v = η v :=
      tendsto_nhds_unique (((hm _ _ _ hb).add (hm _ _ _ hb)).congr fun i =>
        split (hs i) hr hb j d v) (tendsto_pi_nhds.mp s.tends v)
    exact le_antisymm ((le_add_of_nonneg_right (hn (!d))).trans (he.trans hz).le) (hn d)
  have hh := (hp.2 (mask j d) v 0 le_rfl).2
  have hy : HasDerivWithinAt (fun r => P (mask j d) r v) 0 (Set.Ici 0) 0 :=
    ((hasDerivAt_const (0:ℝ) (0:ℂ)).hasDerivWithinAt).congr (fun r hr => ho r hr) (ho 0 le_rfl)
  have hd : UniqueDiffWithinAt ℝ (Set.Ici (0:ℝ)) 0 := uniqueDiffOn_Ici 0 _ Set.self_mem_Ici
  have he := (hh.derivWithin hd).symm.trans (hy.derivWithin hd)
  rw [Time.identical,neg_eq_zero,show P (mask j d) 0 = _ from funext (hp.1 _)] at he
  exact he

end XY.Square.Cusp
