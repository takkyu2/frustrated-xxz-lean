module

public import XXZ.CrownTangent
public import XXZ.WallHamiltonian

/-!
# The two local records of the full Hamiltonian at particle-hole symmetry
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crown

open Walls Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {σ τ : Config (Site L)} {e : Edge L}


abbrev Record (L : ℕ) := Edge L × Bool

def rate (t K : ℝ) (m : Record L) := if m.2 then t else K/2-t

def direct (e : Edge L) : Op (Site L) :=
  diagonal fun σ => if e ∈ walls σ then 0 else 1

def stamp (m : Record L) : Op (Site L) :=
  direct m.1 + if m.2 then Walls.rotate m.1 else 0

def evolution (t K : ℝ) (L : ℕ) :=
  ∑ m : Record L, ((rate t K m:ℝ):ℂ) • stamp m

theorem rate_pos (ht : 0 < t) (hk : 2*t < K) (m : Record L) :
    0 < rate t K m := by unfold rate; split <;> linarith

theorem count_direct (σ : Config (Site L)) :
    (∑ e : Edge L, if e ∈ walls σ then (0:ℂ) else 1) =
    ↑(2*volume L - (walls σ).card : ℝ) := by
  have he (e : Edge L) : (if e ∈ walls σ then (0:ℂ) else 1) =
      1 - (if e ∈ walls σ then (1:ℂ) else 0) := by split <;> simp
  simp only [he,sum_sub_distrib,sum_boole,show univ.filter (· ∈ walls σ) = walls σ by ext; simp,sum_const,card_univ,nsmul_eq_mul,
    mul_one,Edge,Fintype.card_prod,Fintype.card_bool,volume]
  push_cast
  ring

theorem evolution_eq (t K : ℝ) (L : ℕ) :
    evolution t K L = -hamiltonian t K (2*K) L := by
  have hf : evolution t K L =
      ((K/2:ℝ):ℂ) • (∑ e, direct (L:=L) e) + (t:ℂ) • ∑ e : Edge L, Walls.rotate e := by
    rw [evolution,Fintype.sum_prod_type,Finset.smul_sum,Finset.smul_sum,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [Fintype.sum_bool,rate,stamp,ite_true,Bool.false_eq_true,ite_false,smul_zero,
      Complex.ofReal_sub,sub_smul,smul_add]
    abel
  have he := center_eq t K L
  rw [Walls.center] at he
  rw [hf,eq_sub_iff_add_eq.mpr he]
  ext σ τ
  simp only [Matrix.add_apply,Matrix.neg_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.sum_apply,smul_eq_mul]
  by_cases h : σ = τ
  · subst τ
    simp only [direct,diagonal_apply_eq,one_apply_eq,count_direct]
    push_cast
    ring
  simp [direct,h]

def number (L : ℕ) : Op (Site L) := diagonal fun σ => (countBits σ:ℂ)

theorem counts (e : Edge L) (σ : Config (Site L)) :
    countBits (switch e σ) = countBits σ := by
  unfold countBits
  exact Equiv.sum_comp (Equiv.swap e.1 (tip e)) (fun x => deltaBit (σ x))

theorem preserve (m : Record L) : Commute (stamp m) (number L) := by
  ext σ τ
  rw [number,mul_diagonal,diagonal_mul]
  by_cases h : σ = τ
  · subst τ; exact mul_comm ..
  have hz : direct m.1 σ τ = 0 := by simp [direct,h]
  by_cases hs : switch m.1 σ = τ
  · rw [← hs,counts]; exact mul_comm ..
  cases he : m.2 <;> simp [stamp,hz,Walls.rotate,hs,he]

theorem commute (t K : ℝ) (L : ℕ) : Commute (evolution t K L) (number L) := by
  unfold evolution
  exact Commute.sum_left _ _ _ (fun i _ => (preserve i).smul_left _)

end XY.Square.Crown
