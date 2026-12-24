module

public import J1J2.CuspSignal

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

theorem far (h : Top (1/2) η) : Tendsto (signal η) cofinite (𝓝 radiusSq) := by
  obtain ⟨s,_⟩ := source h
  have hc := top_clusters (by norm_num : (0:ℝ) < 1/2)
    (K:=2*(1/2)) (by norm_num) h.1 h.2 [(0,false)] [(0,false)]
  have hi : (amplitude η).im = 0 :=
    (Complex.nonneg_iff.mp (word_pos s [(0,false)])).2.symm
  have ha : radiusSq = (amplitude η * amplitude η).re := by
    rw [radiusSq,Neel.radius,← h.2,Square.transverse_eq h.1.1.1,Complex.mul_re,hi]
    ring
  rw [ha]
  refine (Complex.continuous_re.continuousAt.tendsto.comp hc).congr' ?_
  refine Eventually.of_forall fun x => ?_
  have ht := Cusp.same s 0 x []
  simpa [Function.comp_def,relabel,duo,signal] using congrArg Complex.re ht

theorem difference (h : Top (1/2) η) : bx η - bySpin η = radiusSq := by
  have hf {u} (hu : Minimizer (1/2) 1 0 u) := atom_far false (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by norm_num) (by norm_num) hu (by norm_num [Instrument.weight])
  have hm := top_min h
  have hz := (hf hm).sub (hf (hm.phase Complex.norm_I))
  exact tendsto_nhds_unique (hz.congr (f₂:=signal η) (contrast h.1.1)) (far h)

theorem average (h : Top (1/2) η) (hr : 81/10000 ≤ radiusSq) :
    1/30000 < Gram.square (signal η) (Square.square 183) := by
  have he : Gram.square (signal η) (Square.square 183) =
      boxMoment false 183 η - boxMoment false 183 (XY.phase Complex.I η) := by
    simp only [boxMoment,Gram.square,Gram.cross,← contrast h.1.1,sum_sub_distrib,sub_div]
  rw [he]
  have hx : bx η ≤ boxMoment false 183 η :=
    (kernel_pos false h.1.1).weight_le _ (card_pos.mp (by rw [site_card]; positivity))
  have hy := atom_error false (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by norm_num)
    (by norm_num) ((top_min h).phase Complex.norm_I) (by norm_num [Instrument.weight]) 183
  norm_num [irFactor,Instrument.strength,Instrument.weight] at hy
  have hd := difference h
  unfold bySpin at hd
  linarith only [hr,hx,hy,hd]

def steps (x : Cell) := x.1.natAbs + x.2.natAbs

theorem somewhere (h : Top (1/2) η) (hr : 81/10000 ≤ radiusSq) :
    ∃ x : Cell, steps x ≤ 370 ∧ 1/30000 < signal η x := by
  by_contra! hno
  apply (not_le.mpr (average h hr))
  let F := Square.square 183
  have hl (x y : F) : signal η (y.val-x.val) ≤ 1/30000 := by
    apply hno
    have hx := site_inside 183 x
    have hy := site_inside 183 y
    simp only [steps,Prod.fst_sub,Prod.snd_sub]
    omega
  have hc : ((F.card:ℝ)^2) > 0 := by unfold F; rw [site_card]; positivity
  unfold Gram.square Gram.cross
  apply (div_le_iff₀ hc).mpr
  refine le_trans (b:=∑ _i : F, ∑ _j : F, (1:ℝ)/30000)
    (sum_le_sum fun i _ => sum_le_sum fun j _ => hl i j) ?_
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact le_of_eq (by ring)

end CuspBound
end FrustratedXXZ
