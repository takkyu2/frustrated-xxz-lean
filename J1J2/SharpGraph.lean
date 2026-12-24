module

public import J1J2.SharpOsc

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Sharp

open XY XY.Square XY.Square.Instrument XY.Square.Switch Neel Finset Matrix

variable {ω η : State}

variable {X E I O : Type} [Fintype X] [Fintype E] [Fintype I] [Fintype O]
  {f : X ↪ Cell} {G : Instrument.Graph X E}

theorem end_cost (h : Top (1/2) η) (z : E ↪ X × Bool) (u : X → ℝ) :
    ∑ e, XY.pair η 0 (step (z e).2) * (u (z e).1)^2 ≤ total η * ∑ i, (u i)^2 := by
  let val (p : X × Bool) := XY.pair η 0 (step p.2) * (u p.1)^2
  have he : ∑ p, val p = total η * ∑ i, (u i)^2 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [val,← mul_sum,← sum_mul,total]
  rw [← he]
  exact le_trans (le_of_eq (sum_map (univ : Finset E) z val).symm)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ =>
      mul_nonneg (nonneg h p.2) (sq_nonneg _))

theorem graph (h : Top (1/2) η) (hg : G.Lattice f) (u : X → ℝ) :
    readout (XY.phase Complex.I η) f
      (osc (mode spinX u) (localH G (1/2) 1 (2*1))) ≤ 4*total η*∑ i, (u i)^2 := by
  let s : E ↪ X × Bool := ⟨_,G.inj⟩
  let e : E ↪ X × Bool := ⟨fun i => (G.tip i,G.axis i),by
    intro i j h'
    have ha : G.axis i = G.axis j := congrArg Prod.snd h'
    have hb : G.tip i = G.tip j := congrArg Prod.fst h'
    have he := congrArg f hb
    rw [hg,hg,ha] at he
    exact G.inj (Prod.ext (f.injective (add_right_cancel he)) ha)⟩
  let c (i : E) := XY.pair η 0 (step (G.axis i))
  have hs : ∑ i, c i * (u (G.site i))^2 ≤ total η * ∑ j, (u j)^2 := end_cost h s u
  have ht : ∑ i, c i * (u (G.tip i))^2 ≤ total η * ∑ j, (u j)^2 := end_cost h e u
  have hh (i : E) : readout (XY.phase Complex.I η) f
      (osc (mode spinX u) (piece (1/2) 1 (2*1) (G.site i) (G.tip i))) ≤
        2 * (c i * (u (G.site i))^2 + c i * (u (G.tip i))^2) := by
    rw [oscillator h (hg i)]
    unfold c
    linarith only [mul_nonneg (nonneg h (G.axis i)) (sq_nonneg (u (G.site i)-u (G.tip i)))]
  rw [osc_local,readout,moment_sum,Complex.re_sum]
  refine le_trans (sum_le_sum (fun i _ => hh i)) ?_
  rw [← mul_sum,sum_add_distrib]
  linarith only [hs,ht]

theorem response_estimate [Nonempty X] (h : Top (1/2) η) (hg : G.Lattice f)
    {v : I ↪ X} (hv : G.Interior v) (u : I → ℝ) (w : E → ℝ) :
    4 * readout (XY.phase Complex.I η) f
      (mode (spin false f) (spread v u) * response false G f (1/2) 1 w) ≤
      4*total η * (∑ i, (u i)^2) + (∑ e, (w e)^2) := by
  have hw := minimizer h
  have he := energy_test (by norm_num) (by norm_num) hw hg hv (mode (spin false (v.trans f)) u)
    (Instrument.horizontal false w) (Instrument.vertical false G f w)
  rw [response_eq false hg,bill_eq,extend_mode _ _ _ _ (extend_spin _ _ _)] at he
  have ho := observe hw.1 (response_adj ..) (mode_adj (spin_adj false f) _) he
  have hh := graph h hg (spread v u)
  rw [spread_square] at hh
  change readout _ f (osc (mode (spin false f) _) _) ≤ _ at hh
  norm_num [Instrument.weight] at ho
  linarith only [ho,hh]

end FrustratedXXZ.Sharp
