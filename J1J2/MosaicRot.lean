module

public import J1J2.MosaicQuad

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {ω : State} {K t g : ℝ}


open Diamond Stencil TorusFee TorusFee.Harmonic Auxiliary

variable {w r : ℕ}


namespace Quad

def prod (a b : Fin 8) : Fin 8 :=
  ⟨(a.val ^^^ b.val ^^^ (if 4 ≤ a.val ∧ b.val.testBit 1 then 1 else 0)) % 8,
    Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 2800000 in
theorem action (θ u : Fin 8) (x : Cell) :
    turnAt θ (turnAt u x) = turnAt (prod θ u) x := by
  rcases x with ⟨a,b⟩
  fin_cases θ <;> fin_cases u <;> simp [turnAt,Crown.orbit,prod,Nat.testBit]

theorem permute : ∀ θ a b, prod a θ = prod b θ → a = b := by decide +kernel

def aligned (v z : Quad) (θ : Fin 8) :=
  ∀ i, turnAt θ (site (v i)-site (v 0)) = site (z i)-site (z 0)

instance (v z : Quad) (θ : Fin 8) : Decidable (aligned v z θ) := by
  unfold aligned
  infer_instance

variable {v z : Quad} {p : Palette} {θ : Fin 8}

theorem align_pull (hv : v.good p) (hz : z.good p) (h : aligned v z θ)
    (hw : TI ω) (u : Fin 8) :
    pull ((embed hz).trans (place u)) ω =
    pull ((embed hv).trans (place (prod u θ))) ω := by
  let x := place u (z 0) - place (prod u θ) (v 0)
  rw [← pull_shift hw ((embed hv).trans (place (prod u θ))) x]
  congr 1
  apply Function.Embedding.ext
  intro i
  change turnAt u (site (z i)) =
    (turnAt u (site (z 0)) - turnAt (prod u θ) (site (v 0))) +
      turnAt (prod u θ) (site (v i))
  have he := congrArg (turnAt u) (h i)
  rw [action,turn_sub,turn_sub] at he
  exact sub_eq_iff_eq_add.mp he.symm |>.trans (by abel)

theorem same (hv : v.good p) (hz : z.good p) (h : aligned v z θ)
    (hw : TI ω) : signal ω (v.full p) = signal ω (z.full p) := by
  let f : Fin 8 → Fin 8 := fun u => prod u θ
  have hi : Function.Injective f := fun a b => permute θ a b
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  symm
  unfold signal
  congr 1
  rw [← e.sum_comp (fun u => (moment (pull (place u) ω) ((v.full p).op 13)).re)]
  refine sum_congr rfl fun u _ => ?_
  rw [local_value hz hw,align_pull hv hz h hw,local_value hv hw]
  rfl

end Quad

end Mosaic
end FrustratedXXZ
