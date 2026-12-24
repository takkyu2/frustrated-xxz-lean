module

public import J1J2.SharpTop

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Slant

open XY XY.Square XY.Square.Instrument XY.Square.Switch Neel Finset Matrix

variable {ω η : State} {k : Cell → ℝ} {I O : Type} [Fintype I] [Fintype O]

/-- Linear embedding into the index-two diagonal sublattice (followed by its two coset representatives `rep`). -/
def turn (x : Cell) : Cell := (x.1+x.2,x.1-x.2)
def rep (b : Bool) : Cell := if b then step false else 0

theorem lift_inj {x y : Cell} {b d : Bool}
    (h : turn x + rep b = turn y + rep d) : x = y ∧ b = d := by
  cases b <;> cases d <;> simp [turn,rep,step,Prod.ext_iff] at h ⊢ <;> omega

def lift (i : I ↪ Cell) : I × Bool ↪ Cell where
  toFun z := turn (i z.1) + rep z.2
  inj' := fun _ _ h => Prod.ext (i.injective (lift_inj h).1) (lift_inj h).2

theorem difference (x y : Cell) (b d : Bool) :
    turn y + rep d - (turn x + rep b) = turn (y-x) + rep d - rep b := by
  rw [show turn (y-x) = turn y - turn x by ext <;> simp [turn] <;> abel]
  abel

theorem along (x : Cell) (a : Bool) : turn (x+step a) = turn x + diagStep a := by
  cases a <;> ext <;> simp [turn,diagStep,step] <;> ring

theorem on_path (x y : Cell) (b d a : Bool) :
    turn y + rep d + diagStep a - (turn x + rep b) =
      turn (y + step a - x) + rep d - rep b := by
  rw [← difference,along,add_right_comm (turn y) (diagStep a)]

def mix (k : Cell → ℝ) (x : Cell) :=
  (∑ b : Bool, ∑ d : Bool, k (turn x + rep d - rep b))/4

theorem far {w : ℝ} (h : Tendsto k cofinite (𝓝 w)) :
    Tendsto (mix k) cofinite (𝓝 w) := by
  have he (b d : Bool) : Tendsto (fun x => k (turn x + rep d - rep b)) cofinite (𝓝 w) :=
    h.comp (show Function.Injective (fun x => turn x + rep d - rep b) from
      fun _ _ h' => (lift_inj (sub_left_inj.mp h')).1).tendsto_cofinite
  have ht := ((he true true).add (he true false)).add ((he false true).add (he false false))
  unfold mix
  simpa only [Fintype.sum_bool,show (w+w+(w+w))/4 = w by ring] using ht.div_const 4

end FrustratedXXZ.Slant
