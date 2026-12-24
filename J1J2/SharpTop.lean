module

public import J1J2.SharpEnergy
public import J1J2.CuspSignal

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Sharp

open XY XY.Square XY.Square.Instrument XY.Square.Switch Neel Finset Matrix

variable {ω η : State}

theorem z_formula (h : Top (1/2) η) (a : Bool) :
    joint η 0 (step a) - rho η + 1/4 =
      ((η [(0,false),(step a,false)]).re - XY.pair η 0 (step a))/2 := by
  obtain ⟨p,q,hp,hc,hd⟩ := choose_angle (c:=0) (d:=1) (by norm_num)
  have he := Cusp.saving (by norm_num : (0:ℝ) < 1/2) h hp hc hd 0 a
  rw [Cusp.quarter_bond h.1.1.1 hp hc hd,longitudinalBond,zero_add] at he
  have hf (x) : (corr η x x).re = rho η := diag_pair h.1.1 x
  rw [hf,hf] at he
  change _ = (_ - (corr η 0 (step a)).re)/2
  linarith only [he]

theorem total_le (h : Top (1/2) η) :
    total η ≤ 1/2 + Cusp.bonus η / 3 := by
  have hx := star h.1.1
  simp only [total,pairs,Cusp.bonus,Fintype.sum_bool] at hx ⊢
  linarith only [hx,z_formula h true,z_formula h false]

theorem nonneg (h : Top (1/2) η) (a : Bool) :
    0 ≤ XY.pair η 0 (step a) := by
  obtain ⟨s,_⟩ := CuspBound.source h
  exact (Complex.nonneg_iff.mp (Cusp.word_pos s [(0,true),(step a,false)])).1

theorem transverse (h : TI η) (x : Cell) (hn : x ≠ 0) :
    transverseKernel η x = (XY.pair η 0 x + (η [(0,false),(x,false)]).re)/2 := by
  have hz : (η [(0,true),(x,true)]).re = (η [(0,false),(x,false)]).re := by
    simpa [Cusp.duo] using congrArg Complex.re (Cusp.adjoint h.1 hn false)
  have ha : η [(0,false),(x,true)] = η [(x,true),(0,false)] :=
    h.1.valid.swap (u:=[(0,false)]) (v:=[(x,true)]) (by simp [sites,hn.symm])
  have hb := pair_symm h.1 x 0
  simp only [transverseKernel,Complex.add_re,hz,ha,XY.pair] at hb ⊢
  linarith only [hb]

theorem minimizer (h : Top (1/2) η) :
    Square.Minimizes (1/2) 1 (2*1) (XY.phase Complex.I η) := by
  have ht : Square.Minimizes (1/2) 1 (2*1) η := by simpa using h.1
  exact ht.phase Complex.norm_I

end FrustratedXXZ.Sharp
