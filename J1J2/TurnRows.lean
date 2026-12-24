module

public import J1J2.Twelve

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Turn

open Cluster Diag

variable {m : Table Node} {ω : State} {σ : Config Node} {e : Cluster.Bond}
  {v : ℕ → ℕ} {u : Tariff}

def fare (v : ℕ → ℕ) (σ : Config Node) (e : Cluster.Bond) : ℝ :=
  ((bif different (Cluster.code σ) e then v (Cluster.change (Cluster.code σ) e) else 0 : ℕ) : ℝ) /
    v (Cluster.code σ)

theorem quotient (v : ℕ → ℕ) (hd : σ e.1 ≠ σ e.2) : fare v σ e =
    (v (Cluster.code (Diag.flip e.1 e.2 σ)) : ℝ) / v (Cluster.code σ) := by
  rw [fare,(bits σ e).mpr hd,alter hd]
  rfl

theorem Verified.exchange (h : Verified u v) (hm : Rep m) (he : e.1 ≠ e.2) :
    2 * pair m e.1 e.2 ≤ Diag.mean m (fun σ => fare v σ e) := by
  rw [← one_mul (2 * _),← weighted_const hm he]
  apply weighted_le hm
  · intro σ
    exact div_nonneg (Nat.cast_nonneg _) (h.pos σ).le
  intro σ hd _ _
  have hi : Diag.flip e.1 e.2 (Diag.flip e.1 e.2 σ) = σ := by
    funext i
    simp [Diag.flip]
  have hr : Diag.flip e.1 e.2 σ e.1 ≠ Diag.flip e.1 e.2 σ e.2 := by
    simpa [Diag.flip] using hd.symm
  rw [quotient v hd,quotient v hr,hi,one_pow,div_mul_div_comm,mul_comm,div_self]
  exact (mul_pos (h.pos _) (h.pos _)).ne'

theorem Verified.hops (h : Verified u v) (hm : Rep m) (l : List Cluster.Bond)
    (hl : ∀ e ∈ l, e.1 ≠ e.2) :
    Cluster.transfer m l ≤ Diag.mean m
      (fun σ => (transitions v (Cluster.code σ) l : ℝ) / v (Cluster.code σ)) := by
  induction l with
  | nil => simp [Cluster.transfer,transitions,Diag.mean]
  | cons e l ih =>
    simp only [transitions,Cluster.nat_add,Nat.cast_add,add_div,mean_add,Cluster.transfer]
    exact add_le_add (h.exchange hm (hl e (by simp))) (ih fun u hu => hl u (by simp [hu]))

def score (u : Tariff) (m : Table Node) : ℝ :=
  (u.h0:ℝ) * Cluster.transfer m near0 + (u.h1:ℝ) * Cluster.transfer m near1 + (u.hD:ℝ) * Cluster.transfer m diag0 +
    ((u.a0:ℝ) * signs m near0 + (u.a1:ℝ) * signs m near1 + (u.a2:ℝ) * signs m near2 +
      (u.b0:ℝ) * signs m diag0 + (u.b1:ℝ) * signs m diag1 + (u.cross:ℝ) * signs m wide1) -
      ((u.b2:ℝ) * signs m diag2 + (u.cross:ℝ) * signs m wide2)

theorem Verified.bound (h : Verified u v) (hu : m ∈ ensembles Node) : score u m ≤ u.cap := by
  have hm : Rep m := ensemble_family hu
  have h0 := h.hops hm near0 (by decide +kernel)
  have h1 := h.hops hm near1 (by decide +kernel)
  have h2 := h.hops hm diag0 (by decide +kernel)
  have hh := mean_le hm (fun σ _ => h.real_row σ)
  simp only [off,bill,credit,Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc,
    mean_mul,mean_add,occupancy hm,mean_const hu] at hh
  unfold score
  linarith only [hh,mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α:=ℝ) u.h0),
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) u.h1),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) u.hD)]

end Turn
end FrustratedXXZ
