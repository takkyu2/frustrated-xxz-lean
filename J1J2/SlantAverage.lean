module

public import J1J2.SlantBound
public import J1J2.CuspAverage

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Slant

open XY XY.Square XY.Square.Instrument XY.Square.Switch Neel Finset Matrix

variable {ω η : State} {k : Cell → ℝ} {I O : Type} [Fintype I] [Fintype O]

open CuspBound

theorem error (h : Top (1/2) η) (hb : Cusp.bonus η ≤ 1/10000) :
    Gram.square (mix (kernel false (XY.phase Complex.I η))) (Square.square 51) -
      bySpin η ≤ 3*(289/1000)/(2*54) := by
  have ht : Sharp.total η / 2 ≤ 15001/60000 := by linarith only [hb,Sharp.total_le h]
  have hn : 0 ≤ Sharp.total η / 2 :=
    div_nonneg (sum_nonneg fun a _ => Sharp.nonneg h a) (by norm_num)
  have hr : Dyadic.Rate (Sharp.total η / 2) (289/1000) (51+3) := by
    apply Dyadic.rate <;> norm_num <;> linarith only [ht]
  have hf := far (atom_far false (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by norm_num)
    (by norm_num) ((top_min h).phase Complex.norm_I) (by norm_num [Instrument.weight]))
  have he := Dyadic.cofinite_estimate hf (infrared h)
    (reversible (kernel_pos false (Sharp.minimizer h).1))
    hn (by norm_num : (0:ℝ) ≤ 289/1000) hr (by decide) (site_inside 51) (site_card 51)
  norm_num only [Nat.cast_add,Nat.cast_ofNat] at he
  exact he.trans_eq (by ring)

theorem average (h : Top (1/2) η) (hr : 81/10000 ≤ radiusSq)
    (hb : Cusp.bonus η ≤ 1/10000) :
    (1/2:ℝ)^14 < Gram.square (signal η) (tile (Square.square 51)) := by
  have hx : bx η ≤ Gram.square (mix (kernel false η)) (Square.square 51) :=
    lower (kernel_pos false h.1.1) (card_pos.mp (by rw [site_card]; positivity))
  have hy := error h hb
  have hd := CuspBound.difference h
  have he : Gram.square (signal η) (tile (Square.square 51)) =
      Gram.square (mix (kernel false η)) (Square.square 51) -
      Gram.square (mix (kernel false (XY.phase Complex.I η))) (Square.square 51) := by
    rw [← reindex,← reindex]
    simp only [Gram.square,Gram.cross,← contrast h.1.1,sum_sub_distrib,sub_div]
  linarith only [hr,hx,hy,hd,he]

theorem expand_point {F : Finset Cell} (x : tile F) :
    ∃ (i : F) (b : Bool), turn i + rep b = x.val := by
  have hx : x.val ∈ univ.map (lift (inPatch F)) := x.property
  obtain ⟨⟨i,b⟩,_,hi⟩ := mem_map.mp hx
  exact ⟨i,b,hi⟩

theorem short (x y : tile (Square.square 51)) : steps (y.val-x.val) ≤ 107 := by
  obtain ⟨i,b,hi⟩ := expand_point (F:=Square.square 51) x
  obtain ⟨j,d,hj⟩ := expand_point (F:=Square.square 51) y
  have hi' := site_inside 51 i
  have hj' := site_inside 51 j
  rw [← hi,← hj]
  cases b <;> cases d <;> simp [turn,steps,rep,step] <;> omega

/-- If the nearest-neighbor bonus is small, a positive charge-two
correlation already occurs within 107 physical bonds of the origin. -/
theorem nearby (h : Top (1/2) η) (hr : 81/10000 ≤ radiusSq)
    (hb : Cusp.bonus η ≤ 1/10000) :
    ∃ x : Cell, steps x ≤ 107 ∧ (1/2:ℝ)^14 < signal η x := by
  by_contra! hno
  apply not_le.mpr (average h hr hb)
  let F := tile (Square.square 51)
  have hc : 0 < (F.card:ℝ)^2 := by
    have hp : 0 < F.card := by simp [F,tile,site_card]
    positivity
  unfold Gram.square Gram.cross
  apply (div_le_iff₀ hc).mpr
  refine le_trans (b:=∑ _i : F, ∑ _j : F, (1/2:ℝ)^14)
    (sum_le_sum fun i _ => sum_le_sum fun j _ => hno _ (short i j)) ?_
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact le_of_eq (by ring)

end FrustratedXXZ.Slant
