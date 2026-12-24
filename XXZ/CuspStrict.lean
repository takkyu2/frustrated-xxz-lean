module

public import XXZ.CuspBoth
public import XXZ.SpinPole
public import XXZ.FarWords

/-!
# Strict nearest-neighbor charge-two expectation from clustering along an infinite row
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

theorem strict (ht : 0 < t) (he : Neel.Top t η)
    (hm : 0 < M t (2*t) (2*(2*t))) (b : Bool) :
    0 < (η [(0,false),(step b,false)]).re := by
  have hr : Zone t (2*t) := ⟨ht,by rw [abs_of_pos (by positivity)]⟩
  obtain ⟨s,hs⟩ := source_series ht hr.bound he.1 he.2
  have hl := he.1.1.1
  have hv := Complex.nonneg_iff.mp (word_pos s (duo 0 (step b) false))
  refine lt_of_le_of_ne hv.1 ?_
  intro hz
  have hi : η (duo 0 (step b) false) = 0 := Complex.ext hz.symm hv.2.symm
  let x : ℕ → Cell := fun n => (n+1) • step b
  have hn (n) : (0:Cell) ≠ x n := by
    intro h
    cases b
    · have h' := congrArg Prod.fst h
      simp [x,step] at h'
      omega
    · have h' := congrArg Prod.snd h
      simp [x,step] at h'
      omega
  have hu (n : ℕ) : η (duo (x n) 0 false) = 0 := by
    induction n with
    | zero =>
      rw [← reverse_duo hl (hn 0)]
      simpa [x] using hi
    | succ n ih =>
      rw [show x (n+1) = x n + step b from succ_nsmul _ _]
      exact propagate hs hr le_rfl hl (hn n) b ih
  have hx : Function.Injective x := by
    intro m n h
    cases b <;> simp [x,step] at h <;> omega
  have hc := (top_clusters ht hr.bound he.1 he.2 [(0,false)] [(0,false)]).comp
    (hx.tendsto_cofinite.mono_left atTop_le_cofinite)
  have hz' : amplitude η * amplitude η = 0 := by
    refine tendsto_nhds_unique (hc.congr (f₂:=fun _ => (0:ℂ)) fun n => ?_) tendsto_const_nhds
    simpa [relabel,duo] using (reverse_duo hl (hn n) false).trans (hu n)
  have ha := (mul_eq_zero.mp hz').elim id id
  rw [← he.2,transverse_eq hl,ha,Complex.zero_re,mul_zero] at hm
  exact lt_irrefl _ hm

end XY.Square.Cusp
