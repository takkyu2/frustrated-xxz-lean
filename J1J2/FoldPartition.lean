module

public import J1J2.FoldParity

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Fold

open Sector Diag

variable {α β : Type} {P : α → Prop} {Q : β → Prop} {ε : ℝ}

variable {A : α → α → ℤ}

/-- A family of checked representatives suffices. The representative of a
zero row does not need to be in the family. -/
theorem Close.from_representatives (he : 0 ≤ ε) (points : β → α)
    (h : Close Q (fun i j => A (points i) (points j)) ε)
    (index : α → β) (phase : α → ℤ)
    (hi : ∀ i, P i → phase i ≠ 0 → Q (index i))
    (hs : ∀ i, P i → |phase i| ≤ 1)
    (hr : ∀ i, P i → Related A i (points (index i)) (phase i)) :
    Close P A ε := by
  apply h.pull he (fun i => (phase i:ℝ)) index
  · intro i hp hn
    exact hi i hp (by exact_mod_cast hn)
  · intro i hp
    exact_mod_cast hs i hp
  intro i j hp hq
  have hh : A i j = phase i*phase j*A (points (index i)) (points (index j)) := by
    rw [(hr i hp).left,(hr j hq).right,mul_assoc]
  exact_mod_cast hh

theorem Positive.finite {κ : Type} (S : Finset κ) (B : κ → α → α → ℝ)
    (h : ∀ k ∈ S, Positive (B k)) : Positive fun i j => ∑ k ∈ S, B k i j := by
  intro X _ m hm v f
  apply (sum_nonneg fun k hk => h k hk hm v f).trans_eq
  simp only [Sector.expect,Matrix.of_apply,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

/-- No constraints between distinct charges need to be checked numerically. -/
theorem Close.partition (he : 0 ≤ ε) (n : ℕ) (q : α → ℕ)
    (hq : ∀ i, P i → q i ≤ n)
    (hz : ∀ i j, P i → P j → q i ≠ q j → A i j = 0)
    (h : ∀ k ≤ n, Close (fun i => P i ∧ q i = k) A ε) : Close P A ε := by
  classical
  have ha (k : ℕ) : ∃ B : α → α → ℝ, Positive B ∧ (k ≤ n →
      ∀ i j, P i ∧ q i = k → P j ∧ q j = k → |(A i j:ℝ) - B i j| ≤ ε) := by
    by_cases hk : k ≤ n
    · obtain ⟨B,hb,hr⟩ := h k hk
      exact ⟨B,hb,fun _ => hr⟩
    obtain ⟨B,hb,_⟩ := h 0 (Nat.zero_le _)
    exact ⟨B,hb,fun z => (hk z).elim⟩
  choose B hb hr using ha
  let G (k : ℕ) (i : α) : ℝ := if q i = k then 1 else 0
  let C (k : ℕ) (i j : α) := G k i*G k j*B k i j
  have hp (k) : Positive (C k) := Positive.pull (B:=B k) (hb k) (G k) id
  refine ⟨fun i j => ∑ k ∈ range (n+1), C k i j,
    Positive.finite (range (n+1)) C (fun k _ => hp k),?_⟩
  intro i j hi hj
  change |(A i j:ℝ) - ∑ k ∈ range (n+1), C k i j| ≤ ε
  rw [sum_eq_single_of_mem (q i) (s:=range (n+1)) (mem_range.mpr (Nat.lt_succ_of_le (hq i hi)))]
  · by_cases e : q j = q i
    · simpa only [C,G,e,ite_true,one_mul] using hr (q i) (hq i hi) i j ⟨hi,rfl⟩ ⟨hj,e⟩
    rw [hz i j hi hj (Ne.symm e)]
    simpa [C,G,e] using he
  intro k _ hk
  simp [C,G,Ne.symm hk]

end Fold
end FrustratedXXZ
