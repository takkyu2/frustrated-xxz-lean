module

public import J1J2.SectorGram

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Sector

open Diag

variable {n : ℕ} {X : Type} [Fintype X] {m : Table X}

open SquareBand

abbrev RealOp (X : Type) := Matrix (Config X) (Config X) ℝ

def expect (m : Table X) (A : RealOp X) := ∑ σ, ∑ τ, A σ τ * corr m σ τ

theorem expect_add (m : Table X) (A B : RealOp X) :
    expect m (A+B) = expect m A + expect m B := by
  simp only [expect,Matrix.add_apply,add_mul,sum_add_distrib]

theorem expect_diag (m : Table X) (w : Config X → ℝ) :
    expect m (diagonal w) = Diag.mean m w := by
  simp [expect,corr,Matrix.diagonal_apply,Diag.mean,Diag.prob,mul_comm]

theorem expect_zero (m : Table X) : expect m 0 = 0 := by simp [expect]

def cut (F : Gram.Format) (d : ℕ) (c v : Config X → ℕ) : RealOp X :=
  Matrix.of fun σ τ => if c σ = c τ then F.gram d v σ τ else 0

theorem cut_nonneg (h : Rep m) {F : Gram.Format} {d : ℕ} (hf : F.ready d)
    (c v : Config X → ℕ) : 0 ≤ expect m (cut F d c v) := by
  simpa only [expect,cut,Matrix.of_apply,within,ite_mul,mul_ite,zero_mul,mul_zero]
    using gram_nonneg h hf c v

theorem residual (h : m ∈ ensembles X) (A B : RealOp X) {ε : ℝ} (he : 0 ≤ ε)
    (hh : ∀ σ τ, |A σ τ - B σ τ| ≤ ε) :
    expect m A ≤ expect m B + ε * Fintype.card (Config X) := by
  have hb (σ τ) : A σ τ * corr m σ τ ≤
      B σ τ * corr m σ τ + ε/2 * (Diag.prob m σ + Diag.prob m τ) := by
    have hm := mul_le_mul (hh σ τ) (absolute (ensemble_family h) σ τ)
      (by positivity) he
    have hs := le_abs_self ((A σ τ - B σ τ)*corr m σ τ)
    rw [abs_mul] at hs
    unfold corr at *
    linarith only [hs,hm]
  unfold expect
  have hs := sum_le_sum (s:=univ) fun σ _ => sum_le_sum (s:=univ) fun τ _ => hb σ τ
  apply hs.trans_eq
  simp only [mul_add,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,mass_one h]
  ring

theorem upper (h : m ∈ ensembles X) (A : RealOp X) {F : Gram.Format} {d : ℕ}
    (hf : F.ready d) (c v : Config X → ℕ) {ε u : ℝ} (he : 0 ≤ ε)
    (hh : ∀ σ τ, |A σ τ + cut F d c v σ τ - (if σ = τ then u else 0)| ≤ ε) :
    expect m A ≤ u + ε * Fintype.card (Config X) := by
  let B : RealOp X := diagonal fun _ => u
  have hr := residual h (A+cut F d c v) B he (fun σ τ => by
    simpa only [B,Matrix.diagonal_apply,Matrix.add_apply] using hh σ τ)
  rw [expect_add,show expect m B = u from
    (expect_diag _ _).trans (mean_const h u)] at hr
  exact (le_add_of_nonneg_right (cut_nonneg (ensemble_family h) hf c v)).trans hr

end Sector
end FrustratedXXZ
