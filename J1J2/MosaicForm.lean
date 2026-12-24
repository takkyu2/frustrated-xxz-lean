module

public import J1J2.FoldCheck

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}


/-- The checker works with a general integral matrix which preserves charge
and is fixed by global spin inversion. It may contain four-spin operators. -/
structure Form (n : ℕ) where
  cell : Spin n → Spin n → ℤ
  table : ℕ → ℕ → ℤ
  err : ℕ

variable (a : Form n)

def Form.eval : RealOp (Fin n) := Matrix.of fun σ τ => (a.cell σ τ:ℝ)

structure Sound : Prop where
  atCode : ∀ σ τ, a.table (code σ) (code τ) = a.cell σ τ
  sectors : ∀ σ τ, Fold.charge σ ≠ Fold.charge τ → a.cell σ τ = 0
  inverse : ∀ σ τ, a.cell (turn σ) (turn τ) = a.cell σ τ

variable {a}

theorem Sound.separate (h : Sound a)
    (hb : ∀ k ≤ n/2, Close (fun σ => Fold.charge σ = k) a.cell a.err) :
    Close (fun _ => True) a.cell a.err := by
  have he : (0:ℝ) ≤ a.err := Nat.cast_nonneg _
  refine Close.partition he n Fold.charge (fun i _ => charge_bound i)
    (fun _ _ _ _ hx => h.sectors _ _ hx) ?_
  intro k hk
  simp only [true_and]
  by_cases ht : k ≤ n/2
  · exact hb k ht
  apply (hb (n-k) (by omega)).pull he (fun _ => 1) turn
  · intro i hi _
    have := turn_charge i
    omega
  · simp
  intro i j _ _
  rw [h.inverse,one_mul,one_mul]

theorem bounded (hm : m ∈ ensembles (Fin n)) (h : Close (fun _ => True) a.cell a.err) :
    -(a.err:ℝ)*2^n ≤ Sector.expect m a.eval := by
  obtain ⟨B,hB,hR⟩ := h
  let A : RealOp (Fin n) := Matrix.of B
  have ha : 0 ≤ Sector.expect m A := by
    simpa [A] using hB (ensemble_family hm) (fun _ => 1) id
  have hr := Sector.residual hm A a.eval (Nat.cast_nonneg a.err) fun i j => by
    rw [abs_sub_comm]
    exact hR i j trivial trivial
  rw [show Fintype.card (Config (Fin n)) = 2^n by simp [Config]] at hr
  push_cast at hr
  linarith only [hr,ha]

theorem Sound.certify (h : Sound a) {c : Catalogue n} (hc : Covers c)
    (hv : ∀ q ≤ n/2, Respects (c.frame q) a.cell)
    (hp : ∀ q ≤ n/2, ∀ s : Bits, Close (· < c.size q) (small c a.cell q s) a.err)
    (hm : m ∈ ensembles (Fin n)) :
    -(a.err:ℝ)*2^n ≤ Sector.expect m a.eval := by
  apply bounded hm
  apply h.separate
  intro q hq
  apply Close.project_all (c.frame q)
  exact fun b => hc.lift (hv q hq) (Nat.cast_nonneg _) (hp q hq b)

end Mosaic
end FrustratedXXZ
