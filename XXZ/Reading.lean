module

public import XXZ.ExtremeTrial

/-!
# Reading local current and energy derivatives as nested matrix commutators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


open Expansion Matrix
variable {L : ℕ} {T : Generator} {F : Dual L} {ψ : Wave (Site L)} {ω : State}

def SymRead (F : Dual L) : Prop := ∀ A : Op (Site L), F Aᴴ = conj (F A)

theorem SymRead.next (hf : SymRead F) {B : Op (Site L)} (hb : Bᴴ = -B) :
    SymRead (Expansion.pull F B) := by
  intro A
  change F (adOp B Aᴴ) = conj (F (adOp B A))
  rw [← hf]
  simp [adOp,conjTranspose_sub,conjTranspose_mul,hb]
  ring

theorem sum_read (hu : ∀ x, readAt x F = ω) (c : Weights) :
    (F (Expansion.total c L)).re / volume L = (∑ i, c i * ω (Expansion.shape i)).re := by
  have he (x : Site L) (w : Word Cell) : F (atSite x w) = ω w := congrFun (hu x) w
  simp only [Expansion.total,map_sum,map_smul,smul_eq_mul,he,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero]
  exact mul_div_cancel_left₀ _ (volume_pos L).ne'

theorem read_reverse (hf : SymRead F) (hu : ∀ x, readAt x F = ω) (a : Bool) :
    ω [(step a,true),(0,false)] = conj (ω [(0,true),(step a,false)]) := by
  rw [← hu 0]
  simp only [readAt,atSite,relabel_cons,relabel_nil,hop_word,← hf _,hop_adj]

theorem read_field (hf : SymRead F) (hu : ∀ x, readAt x F = ω) (t K μ h : ℝ) :
    (F (fieldOp t K μ h L)).re / volume L = densityEnergy t K μ ω - 2*h*(amplitude ω).re := by
  have he : ω [(0,true)] = conj (ω [(0,false)]) := by
    rw [← hu 0]
    simp only [readAt,atSite,relabel_cons,relabel_nil,wordOp_cons,wordOp_nil,mul_one,
      ← hf _,ladder_adj,Bool.not_false]
  rw [← field_total,sum_read hu]
  simp only [Index,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.sum_unique,field,Expansion.shape,read_reverse hf hu,he,densityEnergy,rho,corr,pairs,joint,amplitude,
    Complex.add_re,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,Complex.conj_re]
  ring

theorem read_current (hf : SymRead F) (hu : ∀ x, readAt x F = ω) (t : ℝ) :
    (F (current t L false)).re / volume L = currentMean t ω := by
  rw [← flux_total,sum_read hu]
  simp [Index,Fintype.sum_sum_type,Fintype.sum_prod_type,Expansion.flux,
    Expansion.shape,read_reverse hf hu,currentMean,horizontal,corr,mul_assoc]
  ring

theorem read_first (hi : UniformWave ψ) (hb : (T.box L)ᴴ = -T.box L) (t : ℝ) :
    currentMean t (T.action (inBox L ψ)) =
      (ev ψ (adOp (T.box L) (current t L false))).re / volume L := by
  have he : SymRead (value ψ) := ev_adjoint ψ
  exact (read_current (he.next hb) (fun x => (T.read x _).symm.trans
    (congrArg T.action (read_value hi x))) t).symm

theorem read_second (hi : UniformWave ψ) (hb : (T.box L)ᴴ = -T.box L) (t K μ h : ℝ) :
    densityEnergy t K μ (T.action (T.action (inBox L ψ))) -
      2*h*(amplitude (T.action (T.action (inBox L ψ)))).re =
      (ev ψ (adOp (T.box L) (adOp (T.box L) (fieldOp t K μ h L)))).re / volume L := by
  have he : SymRead (value ψ) := ev_adjoint ψ
  exact (read_field ((he.next hb).next hb)
    (ω := T.action (T.action (inBox L ψ))) (fun x => by
      rw [← T.read,← T.read,read_value hi]) t K μ h).symm

end XY.Square.Dynamic
