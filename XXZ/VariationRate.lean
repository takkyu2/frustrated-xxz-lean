module

public import XXZ.ResidualSum

/-!
# Dependence of the residual estimate on the phase of the drive
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] {G : BulkOp} {T : ι → Tone} {P : ℝ}

theorem Varies.const {A : BulkOp} (ha : LocalSum A) : Varies (fun _ => A) :=
  fun _ _ _ => Follows.const ha

theorem Varies.add {A B : ℝ → BulkOp} (h : Varies A) (k : Varies B) :
    Varies (fun t => A t + B t) := fun u x ht => (h u x ht).add (k u x ht)

theorem Varies.scale {A : ℝ → BulkOp} (h : Varies A) {c : ℝ → ℝ} (hc : Continuous c) :
    Varies (fun t => c t • A t) := fun u x ht =>
  (h u x ht).scale ((hc.tendsto x).comp ht)

theorem Varies.sum {F : ι → ℝ → BulkOp} (h : ∀ i, Varies (F i)) :
    Varies (fun t => ∑ i, F i t) :=
  fun u x ht => Follows.sum univ (fun j _ => h j u x ht)

theorem Chord.variation (h : Chord G T P) (hg : LocalSum G) :
    Varies (fun t => fine G (leftOver T t)) := by
  simp only [fine,leftOver,bracket_sum]
  apply Varies.scale _ (continuous_const (y := (-(1/2):ℝ)))
  simp only [sum_bracket]
  refine Varies.sum fun i => Varies.sum fun j => ?_
  simp only [Tone.tail,br_scale,br_scale']
  apply Varies.scale _ (by fun_prop)
  apply Varies.scale _ (by fun_prop)
  exact Varies.const ((h.valid i).lr.br ((h.valid j).lr.br hg))

theorem Chord.local_effect (h : Chord G T P) : LocalSum (effect T) := by
  apply LocalSum.sum
  intro i _
  have hh := h.valid i
  exact ((hh.lm.br hh.lc).add (hh.ln.br (hh.ls.add hh.lr))).real _

end XY.Square.Pulse
