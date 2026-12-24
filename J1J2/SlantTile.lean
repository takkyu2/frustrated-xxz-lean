module

public import J1J2.SlantCore
public import J1J2.DyadicSquare

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Slant

open XY XY.Square XY.Square.Instrument XY.Square.Switch Neel Finset Matrix

variable {ω η : State} {k : Cell → ℝ} {I O : Type} [Fintype I] [Fintype O]

open Gram

theorem reversible (h : IsKernel k) : Dyadic.EvenKernel (mix k) := by
  intro x y
  unfold mix
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  rw [← difference,← difference]
  exact Dyadic.original h _ _

omit [Fintype I] in
theorem pair_lift (i : I ↪ Cell) (x : I) (b : Bool) : lift i (x,b) = turn (i x) + rep b := rfl

theorem cross_eq (k : Cell → ℝ) (i : I ↪ Cell) (j : O ↪ Cell) :
    cross k (lift i) (lift j) = 4 * cross (mix k) i j := by
  simp only [cross,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [pair_lift,difference,mix]
  ring

def tile (F : Finset Cell) := univ.map (lift (inPatch F))

theorem reindex (k : Cell → ℝ) (F : Finset Cell) :
    Gram.square k (tile F) = Gram.square (mix k) F := by
  rw [tile,square_mapped,cross_eq]
  change _ = cross (mix k) (inPatch F) (inPatch F) / (F.card:ℝ)^2
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Nat.cast_mul,
    Nat.cast_ofNat,mul_pow,div_mul_eq_div_div]
  ring

theorem lower (h : IsKernel k) {F : Finset Cell} (hf : F.Nonempty) :
    Gram.weight k ≤ Gram.square (mix k) F := by
  rw [← reindex]
  apply h.weight_le
  have : Nonempty F := hf.to_subtype
  exact univ_nonempty.map

end FrustratedXXZ.Slant
