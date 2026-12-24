module

public import J1J2.SeamAverage
public import J1J2.Exchange
public import J1J2.Thermodynamic
public import XY.TrialState

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

open XY.Square XY.Square.Neel

variable {X : Type} [Fintype X] {i j : X} {m : Table X} {ω : State}

theorem pauli_edge (h : i ≠ j) (t K : ℝ) :
    edgeH t K i j =
      ((-t/2:ℝ):ℂ) • (horizontal i * horizontal j - lateral i * lateral j) +
      ((K/4:ℝ):ℂ) • (vertical i * vertical j) := by
  rw [edgeH_eq]
  simp only [horizontal,lateral,vertical,spinZ,two_smul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,hop,ladder_commute h false true]
  push_cast
  module

def link (m : Table X) (t K : ℝ) (i j : X) :=
  -2*t*((moment m (pauliZ i * pauliZ j)).re - (moment m (skewY i * skewY j)).re) +
  K*(moment m (pauliX i * pauliX j)).re

theorem turn_link (hm : m ∈ ensembles X) (h : i ≠ j) (t K : ℝ) :
    4*(moment (XY.spin halfAngle halfAngle m) (edgeH t K i j)).re = link m t K i j := by
  obtain ⟨U,hu⟩ := rotation X rot_unit
  have hz (i : X) : vertical i = -pauliZ i := by
    rw [vertical,pauliZ,two_smul,two_smul]
    abel
  rw [hu.moment_eq (ensemble_family hm),pauli_edge h]
  simp only [act_add,act_sub,act_smul,hu.gate.act_mul,hu.x,hu.y,hu.z,rot_sin,rot_cos,
    Complex.ofReal_one,Complex.ofReal_zero,zero_smul,one_smul,add_zero,zero_sub,
    Matrix.neg_mul,Matrix.mul_neg,neg_neg,moment_add,moment_sub,moment_smul,Complex.add_re,Complex.sub_re,
    Complex.re_ofReal_mul,link]
  simp only [hz,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  change _ = -2*t*((moment m (pauliZ i * pauliZ j)).re -
    (moment m (lateral i * lateral j)).re) + K*(moment m (horizontal i * horizontal j)).re
  ring

theorem read_bond (hw : TI ω) (f : X ↪ Cell) (i j : X) (t K : ℝ) :
    (moment (pull f ω) (edgeH t K i j)).re = bondMean t K ω (f j - f i) := by
  have he (w : Word Cell) := hw.2 (f i) w
  have hp : pair (pull f ω) i j = pair ω 0 (f j-f i) := by
    simpa [pair,pull] using congrArg Complex.re (he [(0,true),(f j-f i,false)])
  have hj : joint (pull f ω) i j = joint ω 0 (f j-f i) := by
    simpa [joint,pull] using congrArg Complex.re (he [(0,true),(0,false),(f j-f i,true),(f j-f i,false)])
  have hd (a : X) : pair (pull f ω) a a = pair ω 0 0 := diag_pair hw (f a)
  have hm : pull f ω ∈ ensembles X := hw.1 _ _
  rw [local_edge hm,hp,hj,hd,hd,bondMean]
  ring

theorem average_value {A : Table Patch}
    (h : ∀ w, (4:ℂ)*pull root ω w = ∑ i : Row, pull (face i) A w) (M : Op Face) :
    (4:ℂ)*moment (pull root ω) M = ∑ i, moment (pull (face i) A) M := by
  simp only [moment,Finset.mul_sum]
  rw [sum_comm (s:=univ (α:=Row))]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← Finset.mul_sum,← h]
  ring

theorem shifted_value {A : Table Patch} (hw : TI ω)
    (h : ∀ w, (4:ℂ)*pull root ω w = ∑ i : Row, pull (face i) A w)
    {a b : Face} (hne : a ≠ b) (t K : ℝ) :
    16*bondMean t K (swapX ω) (root b-root a) =
      ∑ i, link (pull (face i) A) t K a b := by
  have hm : pull root ω ∈ ensembles _ := hw.1 _ _
  have hs : pull root (swapX ω) = XY.spin halfAngle halfAngle (pull root ω) :=
    funext fun _ => spin_relabel ..
  rw [← read_bond (swapX_ti hw) root a b,hs,show (16:ℝ)=4*4 by norm_num,
    mul_assoc,turn_link hm hne,link]
  have hv (M : Op Face) : 4*(moment (pull root ω) M).re =
      ∑ i, (moment (pull (face i) A) M).re := by
    have he := congrArg Complex.re (average_value h M)
    rw [show (4:ℂ) = ((4:ℝ):ℂ) by norm_num, Complex.re_ofReal_mul,Complex.re_sum] at he
    exact he
  simp only [link,sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,← hv]
  ring

end Seam

end FrustratedXXZ
