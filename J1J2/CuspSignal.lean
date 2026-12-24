module

public import J1J2.CuspPair

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace CuspBound

open Cusp Time Expansion Selection Pulse.Iso Neel
open scoped ComplexOrder

variable {η : State} {i j k : Cell} {b d : Bool} {y z : ℝ}
variable {s : Series (1/2) 1 (2*1) η}

def signal (η : State) (x : Cell) := (η (duo x 0 false)).re

theorem source (h : Top (1/2) η) :
    ∃ s : Series (1/2) 1 (2*1) η, ∀ n, PureField (s.p n) := by
  apply source_series zone.pos zone.bound
  · simpa using h.1
  · simpa using h.2

theorem origin (s : Series (1/2) 1 (2*1) η) : signal η 0 = 0 := by
  have he : η (duo 0 0 false) = 0 := by
    refine tendsto_nhds_unique ((tendsto_pi_nhds.mp s.tends (duo 0 0 false)).congr
      (f₂:=fun _ => 0) fun n => ?_) tendsto_const_nhds
    simp [Box.state,inBox,pureMoments,project_duo,ladder_nilpotent,ev]
  rw [signal,he,Complex.zero_re]

theorem even (h : TI η) (x : Cell) : signal η (-x) = signal η x := by
  by_cases hn : x = 0
  · simp [hn]
  have he := h.2 x (duo (-x) 0 false)
  simp [duo,relabel] at he
  rw [signal,signal,reverse_duo h.1 hn]
  exact congrArg Complex.re he.symm

theorem contrast (h : TI η) (x : Cell) :
    kernel false η x - kernel false (XY.phase Complex.I η) x = signal η x := by
  have he : η (duo 0 x true) = conj (η (duo x 0 false)) :=
    h.1.valid.conj (duo x 0 false)
  have hf : η (duo 0 x false) = η (duo x 0 false) := by
    by_cases hn : x = 0
    · rw [hn]
    exact reverse_duo h.1 (Ne.symm hn) false
  unfold duo at he hf
  simp [Instrument.kernel,transverseKernel,signal,duo,XY.phase,XY.rotate,wordPhase,he,hf]
  ring

theorem top_min (h : Top (1/2) η) : Minimizer (1/2) 1 0 η := by
  refine ⟨h.1.1,fun u hu => ?_⟩
  rw [zero_density,zero_density]
  have hm := h.1.2 u hu
  norm_num at hm ⊢
  exact hm

end CuspBound
end FrustratedXXZ
