module

public import XXZ.BoardMean

/-!
# Coset mean and staggered moment of a prepared ensemble
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}

open XY.Square.Dynamic Switch
variable {m : Table (Site L)} {u : Word Cell} {μ : ℝ}


theorem four : Even (1+3 : ℕ) := ⟨2,rfl⟩

def signedWord (ω : State) (u : Word Cell) :=
  block 1 (fun j => color 1 j • atPos ω u (liftSite 1 j))

def num : Word Cell := [(0,true),(0,false)]

def mag (ω : State) := (signedWord ω num).re

theorem mag_cont : Continuous mag := by
  unfold mag signedWord block atPos
  fun_prop

theorem mag_ti (h : TI ω) : mag ω = 0 := by
  have he (x : Cell) : atPos ω num x = ω num := h.2 x _
  simp only [mag,signedWord,he,block,smul_smul,← Finset.sum_smul]
  have hu := color_zero four
  simp only [block,smul_eq_mul] at hu
  rw [hu,zero_smul,Complex.zero_re]

theorem picked_mean (hl : Even (L+3)) (m : Table (Site L)) :
    cellMean 1 (view (picked m)) = view (central m) := by
  funext u
  rw [mean_word]
  simp only [atPos,picked_word hl,← color.eq_def,block,smul_add,sum_add_distrib,smul_smul,← sum_smul]
  have hu := color_zero four
  simp only [block,smul_eq_mul] at hu
  rw [hu,zero_smul,add_zero]
  rw [sum_weight,one_smul]

theorem picked_signed (hl : Even (L+3)) (m : Table (Site L)) (u : Word Cell) :
    signedWord (view (picked m)) u = contrast m u := by
  simp only [signedWord,atPos,picked_word hl,← color.eq_def,smul_add,smul_smul,color_unit,one_smul]
  simp only [block,smul_add,sum_add_distrib,smul_smul,← sum_smul]
  have hu := color_zero four
  simp only [block,smul_eq_mul] at hu
  rw [hu,zero_smul,zero_add]
  rw [sum_weight,one_smul]

theorem picked_period (hl : Even (L+3)) (m : Table (Site L)) (x : Cell) (u : Word Cell) :
    view (picked m) (plane.word ((1+3) • x) u) = view (picked m) u := by
  have hh := picked_word hl m u 0
  rw [show plane.word 0 u = u by simp [Shifts.word,plane,relabel],stagger_zero,one_smul] at hh
  rw [picked_word hl,even_sign four,one_smul,hh]

theorem board_read (hl : Even (L+3)) (hm : m ∈ ensembles (Site L)) :
    (moment m (board L)).re / volume L = (contrast m num).re := by
  have hf (i : Site L) : (moment m (fluct 0 L i)).re =
      (m (relabel (shiftMap L i) num)).re - 1/2 := by
    have hr : Rep m := ensemble_family hm
    have h₁ : moment m 1 = 1 := by rw [← wordOp_nil,hr.word,ensemble_empty hm]
    have hh := hr.word (relabel (shiftMap L i) num)
    simp only [num,relabel_cons,relabel_nil,wordOp_cons,wordOp_nil,mul_one] at hh
    simp only [fluct,occ,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,Pi.smul_apply,
      letter,moment_sub,← Complex.coe_smul,moment_smul,hh,Complex.sub_re,Complex.re_ofReal_mul]
    norm_num [h₁,num]
  have hu := color_zero hl
  rw [board,spread_real,moment_sum,Complex.re_sum,contrast]
  simp only [block,smul_eq_mul] at hu
  simp only [← Complex.coe_smul,moment_smul,Complex.re_ofReal_mul,hf,block,Complex.re_sum,
    smul_eq_mul,div_eq_inv_mul,Finset.mul_sum,mul_sub,sum_sub_distrib]
  have hz : ∑ i, (volume L)⁻¹ * (color L i * ((2:ℝ)⁻¹ * 1)) = 0 := by
    rw [← show (0:ℝ) * (2⁻¹ * 1) = 0 from zero_mul _,← hu,Finset.sum_mul]
    simp only [mul_assoc]
  linarith

end Axis

end XY.Square.Pulse
