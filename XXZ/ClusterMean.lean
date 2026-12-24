module

public import XXZ.ClusterBits

/-!
# Positive local row weights control all mixed-state expectations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cluster

open Finset Diag

variable {m : Table Node} {ω : State} {σ : Config Node} {e : Bond}

def debit (σ : Config Node) (e : Bond) : ℝ :=
  ((bif different (code σ) e then witness (change (code σ) e) else 0 : ℕ) : ℝ) / witness (code σ)

theorem wpos (σ : Config Node) : 0 < (witness (code σ) : ℝ) := by
  exact_mod_cast (show 0 < witness (code σ) from (checked σ).1)

theorem ratio (hd : σ e.1 ≠ σ e.2) : debit σ e =
    (witness (code (Diag.flip e.1 e.2 σ)) : ℝ) / witness (code σ) := by
  rw [debit,(bits σ e).mpr hd,alter hd]
  rfl

theorem exchange (hm : Rep m) (he : e.1 ≠ e.2) :
    2 * pair m e.1 e.2 ≤ mean m (fun σ => debit σ e) := by
  rw [← one_mul (2 * _),← weighted_const hm he]
  apply weighted_le hm
  · intro σ
    exact div_nonneg (Nat.cast_nonneg _) (wpos σ).le
  intro σ hd _ _
  have hi : Diag.flip e.1 e.2 (Diag.flip e.1 e.2 σ) = σ := by
    funext i
    simp [Diag.flip]
  have hr : Diag.flip e.1 e.2 σ e.1 ≠ Diag.flip e.1 e.2 σ e.2 := by
    simpa [Diag.flip] using hd.symm
  rw [ratio hd,ratio hr,hi,one_pow,div_mul_div_comm,mul_comm,div_self]
  exact (mul_pos (wpos _) (wpos _)).ne'

def transfer (m : Table Node) : List Bond → ℝ
  | [] => 0
  | e::l => 2 * pair m e.1 e.2 + transfer m l

def signs (m : Table Node) : List Bond → ℝ
  | [] => 0
  | e::l => pair m e.1 e.1 + pair m e.2 e.2 - 2 * joint m e.1 e.2 + signs m l

theorem nat_add (a b : ℕ) : Nat.add a b = a + b := rfl

theorem motion (hm : Rep m) (l : List Bond) (hl : ∀ e ∈ l, e.1 ≠ e.2) :
    transfer m l ≤ mean m (fun σ => (steps (code σ) l : ℝ) / witness (code σ)) := by
  induction l with
  | nil => simp [transfer,steps,mean]
  | cons e l ih =>
    simp only [steps,nat_add,Nat.cast_add,add_div,mean_add,transfer]
    exact add_le_add (exchange hm (hl e (by simp))) (ih fun u hu => hl u (by simp [hu]))

theorem indicator (σ : Config Node) (e : Bond) :
    ((bif different (code σ) e then 1 else 0 : ℕ) : ℝ) =
      (if σ e.1 then 1 else 0) + (if σ e.2 then 1 else 0) -
        2 * (if σ e.1 ∧ σ e.2 then 1 else 0) := by
  simp only [different,bit]
  cases σ e.1 <;> cases σ e.2 <;> norm_num

theorem occupancy (hm : Rep m) (l : List Bond) :
    mean m (fun σ => (count (code σ) l : ℝ)) = signs m l := by
  induction l with
  | nil => simp [signs,count,mean]
  | cons e l ih =>
    simp only [count,nat_add,Nat.cast_add,indicator,mean_add,mean_sub,mean_mul,mean_num hm,
      mean_joint hm,ih,signs]

def bound (m : Table Node) : ℝ :=
  2 * (96*transfer m near0 + 52*transfer m near1 + 113*signs m near0 + 40*signs m near1 +
    7*signs m near2 + 40*signs m diag0 + 21*signs m wide1 - signs m diag1 -
    18*signs m diag2 - 21*signs m wide2)

theorem row (σ : Config Node) :
    2 * ((hops (code σ) : ℝ) / witness (code σ) + increase (code σ)) ≤
      1943 + 2 * (decrease (code σ) : ℝ) := by
  have hp := wpos σ
  field_simp
  rw [mul_comm (witness (code σ) : ℝ), mul_comm (witness (code σ) : ℝ)]
  exact_mod_cast (checked σ).2

theorem local_bound (hu : m ∈ ensembles Node) : bound m ≤ 1943 := by
  have hm : Rep m := ensemble_family hu
  have h0 := motion hm near0 (by decide +kernel)
  have h1 := motion hm near1 (by decide +kernel)
  have hh := mean_le hm (fun σ _ => row σ)
  simp only [hops,increase,decrease,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,
    mul_div_assoc,mean_mul,mean_add,occupancy hm,mean_const hu] at hh
  unfold bound
  linarith only [hh,h0,h1]

end XY.Square.Cluster
