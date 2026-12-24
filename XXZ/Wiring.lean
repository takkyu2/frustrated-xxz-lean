module

public import XXZ.Sound

/-!
# From local operator signals to finite waveforms
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {G : BulkOp} {A B U U' V V' : Signal} {P M : ℝ}

def build (G : BulkOp) (A B U V : Signal) (L : ℕ) : Waveform (Site L) :=
  ⟨G L,fun r => A r L,fun z => B z L,fun r => U r L,fun r => V r L⟩

def sym (T : BulkOp) := (1/2:ℝ) • (T + star T)

theorem sym_apply (T : BulkOp) (L : ℕ) : sym T L = herm (T L) := rfl

def residual (G A U U' : BulkOp) := A + (U' + bracket U G)

def induced (G A B U U' V V' : BulkOp) :=
  B + (V' + bracket V G + bracket U A) + (1/2:ℝ) • bracket U (U' + bracket U G)

def fine (G R : BulkOp) := -(1/2:ℝ) • bracket R (bracket R G)

structure Wired (G : BulkOp) (A B U U' V V' : Signal) : Prop where
  x : ∀ L, Differentiable ℂ (fun r => A r L)
  y : ∀ L, Differentiable ℂ (fun z => B z L)
  G : LocalSum G
  A : Managed A
  B : Managed B
  U : Mode U U'
  V : Mode V V'


namespace Wired

variable (h : Wired G A B U U' V V')
include h

theorem row (L : ℕ) (z r : ℂ) :
    ((build G A B U V L).atTime z r).row = residual G (A r) (U r) (U' r) L := by
  simp only [build,Waveform.atTime,Frame.row,(h.U.der _ _).deriv]
  rfl

theorem column (L : ℕ) (z r : ℂ) :
    ((build G A B U V L).atTime z r).col =
      induced G (A r) (B z) (U r) (U' r) (V r) (V' r) L := by
  simp only [build,Waveform.atTime,Frame.col,(h.U.der _ _).deriv,(h.V.der _ _).deriv]
  rfl

theorem bounded (M P : ℝ) : ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (L : ℕ) (z : ℂ), ‖z‖ ≤ M → ∀ r : ℂ, ‖r‖ ≤ P+1 →
      ((build G A B U V L).atTime z r).Bounded d C := by
  have hh := ((Managed.const h.G).later (P+1)).and
    ((h.A.later (P+1)).and ((h.B.later M).and
    ((h.U.first.later (P+1)).and ((h.U.second.later (P+1)).and
    ((h.V.first.later (P+1)).and (h.V.second.later (P+1)))))))
  obtain ⟨⟨d,C⟩,hn,hg,ha,hb,hu,hi,hv,hj⟩ := ((eventually_ge_atTop (0,(0:ℝ))).and hh).exists
  refine ⟨d,C,hn.2,fun L z hz r hr => ?_⟩
  simp only [build,Waveform.atTime,Frame.Bounded,(h.U.der _ _).deriv,(h.V.der _ _).deriv]
  exact ⟨hg _ hr _,ha _ hr _,hb _ hz _,hu _ hr _,hi _ hr _,hv _ hr _,hj _ hr _⟩

end Wired

end XY.Square.Pulse
