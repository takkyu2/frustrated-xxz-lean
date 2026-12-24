module

public import J1J2.FoldFrame

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Fold

open Sector Diag

variable {α β : Type} {P : α → Prop} {Q : β → Prop} {ε : ℝ}

variable {n : ℕ} {l : List (Link n)} {σ τ : Spin n} {u : ℤ}

/-- Shared table of orbit representatives across all eight symmetry characters;
orbits with negative stabilizers produce zero Gram rows and may remain in the list. -/
structure Catalogue (n : ℕ) where
  frame : ℕ → Frame (Spin n)
  size : ℕ → ℕ
  point : ℕ → ℕ → Spin n
  index : Spin n → ℕ
  back : Spin n → Bits

def Covers (c : Catalogue n) : Prop :=
  ∀ i, c.index i < c.size (charge i) ∧
    frameAct (c.frame (charge i)) (c.back i) (c.point (charge i) (c.index i)) = i

def small (c : Catalogue n) (A : Spin n → Spin n → ℤ) (q : ℕ) (b : Bits) (i j : ℕ) :=
  Fold.project (c.frame q) A b (c.point q i) (c.point q j)

variable {A : Spin n → Spin n → ℤ} {c : Catalogue n} {q : ℕ} {s : Bits}

theorem Covers.lift (h : Covers c) (hv : Respects (c.frame q) A) (he : 0 ≤ ε)
    (hc : Close (· < c.size q) (small c A q s) ε) :
    Close (fun σ => charge σ = q) (Fold.project (c.frame q) A s) ε := by
  refine Close.from_representatives he (c.point q) hc c.index
    (fun i => phase s (c.back i)) ?_ (fun i _ => phase_bound _ _) ?_
  · intro i hi _
    rw [← hi]
    exact (h i).1
  intro i hi
  have hx := (h i).2
  rw [hi] at hx
  have hr := hv.relation s (c.back i) (c.point q (c.index i))
  rw [hx] at hr
  exact hr

theorem certify (h : Covers c) (he : 0 ≤ ε)
    (hv : ∀ q ≤ n/2, Respects (c.frame q) (kernel l u))
    (hc : ∀ q ≤ n/2, ∀ s, Close (· < c.size q) (small c (kernel l u) q s) ε)
    {m : Table (Fin n)} (hm : m ∈ ensembles (Fin n)) :
    value l m ≤ (u:ℝ) + ε*2^n := by
  apply Fold.cost hm he
  apply all_charges he
  intro q hq
  apply Close.project_all (c.frame q)
  exact fun b => h.lift (hv q hq) he (hc q hq b)

def mirrors (p r : Mirror n) (hc : Function.Commute p.act r.act) (k : ℕ) : Frame (Spin n) :=
  if 2*k = n then
    ⟨p.perm,r.perm,turn,p.invol,r.invol,turn_invol,p.comm r hc,p.comm_turn,r.comm_turn⟩
  else
    ⟨p.perm,r.perm,id,p.invol,r.invol,fun _ => rfl,p.comm r hc,fun _ => rfl,fun _ => rfl⟩

theorem mirrors_respect {p r : Mirror n} {hc : Function.Commute p.act r.act}
    (hp : p.Maintains l) (hr : r.Maintains l) (u : ℤ) (k : ℕ) :
    Respects (mirrors p r hc k) (kernel l u) := by
  unfold mirrors
  split
  · exact ⟨kernel_symm l u,p.stable hp u,r.stable hr u,turn_inv l u⟩
  exact ⟨kernel_symm l u,p.stable hp u,r.stable hr u,fun _ _ => rfl⟩

end Fold
end FrustratedXXZ
