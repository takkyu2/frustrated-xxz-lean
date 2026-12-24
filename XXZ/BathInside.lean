module

public import XXZ.BathProbe

/-!
# Both reflected copies preserve every local correlation on their own side
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X}

variable (d : Partition X I) (A B : Probe) (p q : I)

theorem ll (ψ : Wave X) :
    obs ψ A B (d.l p) (d.l q) = cross (d.pack ψ) (A.atSite p * B.atSite q) 1 := by
  rw [obs,((act_l d A p).mul (act_l d B q)).ev,one_mul]

theorem rr (ψ : Wave X) :
    obs ψ A B (d.r p) (d.r q) = cross (d.pack ψ) 1 (A.atSite p * B.atSite q) := by
  rw [obs,((act_r d A p).mul (act_r d B q)).ev,one_mul]

theorem front_l (ψ : Wave X) :
    obs (d.front ψ) A B (d.l p) (d.l q) = obs ψ A B (d.l p) (d.l q) := by
  rw [ll,ll,d.pack_front,cross_left]

theorem front_r (ψ : Wave X) :
    obs (d.front ψ) A B (d.r p) (d.r q) = obs ψ A B (d.l p) (d.l q) := by
  rw [ll,rr,d.pack_front,cross_left']

theorem back_r (ψ : Wave X) :
    obs (d.back ψ) A B (d.r p) (d.r q) = obs ψ A B (d.r p) (d.r q) := by
  rw [rr,rr,d.pack_back,cross_right]

theorem back_l (ψ : Wave X) :
    obs (d.back ψ) A B (d.l p) (d.l q) = obs ψ A B (d.r p) (d.r q) := by
  rw [ll,rr,d.pack_back,cross_right']

def point (ψ : Wave X) (A : Probe) (i : X) := (ev ψ (A.atSite i)).re

theorem front_pt (ψ : Wave X) :
    point (d.front ψ) A (d.l p) = point ψ A (d.l p) ∧
    point (d.front ψ) A (d.r p) = point ψ A (d.l p) := by
  simp only [point,(act_l d A p).ev,(act_r d A p).ev,d.pack_front,cross_left,cross_left',and_self]

theorem back_pt (ψ : Wave X) :
    point (d.back ψ) A (d.l p) = point ψ A (d.r p) ∧
    point (d.back ψ) A (d.r p) = point ψ A (d.r p) := by
  simp only [point,(act_l d A p).ev,(act_r d A p).ev,d.pack_back,cross_right,cross_right',and_self]

theorem flip_crossed (ψ : Wave X) :
    obs ψ A B (d.r q) (d.l p) = obs ψ B A (d.l p) (d.r q) := by rw [rl,lr]

end XY.Square.Bath
