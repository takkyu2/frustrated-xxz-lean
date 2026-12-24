module

public import J1J2.FoldGram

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

def charge (σ : Spin n) := ∑ i, (σ i).toNat

theorem charge_bound (σ : Spin n) : charge σ ≤ n := by
  have hh (i : Fin n) : (σ i).toNat ≤ 1 := by cases σ i <;> decide
  simpa [charge] using sum_le_sum (s:=univ) fun i _ => hh i

theorem charge_flip (x y : Fin n) (σ : Spin n) : charge (Diag.flip x y σ) = charge σ :=
  Equiv.sum_comp (Equiv.swap x y) (fun i => (σ i).toNat)

def localTerm (σ τ : Spin n) (a : Link n) : ℤ :=
  (if σ = τ then (if σ a.x = σ a.y then a.z else -a.z) else 0) +
    (if σ a.x = σ a.y then 0 else (if τ = Diag.flip a.x a.y σ then a.t else 0))

def kernel (l : List (Link n)) (u : ℤ) (σ τ : Spin n) : ℤ :=
  (if σ = τ then u else 0) - (l.map (localTerm σ τ)).sum

theorem matrix_formula (l : List (Link n)) (σ τ : Spin n) :
    ((l.map (localTerm σ τ)).sum:ℝ) = matrix l σ τ := by
  induction l with
  | nil => simp [matrix,onsite,hopAt]
  | cons a l ih =>
    have hf : a.field (code σ) = if σ a.x = σ a.y then a.z else -a.z := by
      simp only [Link.field,Link.flag,Sector.bit]
      cases σ a.x <;> cases σ a.y <;> simp
    rw [List.map_cons,List.sum_cons,Int.cast_add,ih,matrix_add,Matrix.add_apply,
      Matrix.add_apply,Matrix.diagonal_apply,hf,Link.exchange_eq]
    simp only [localTerm,Int.cast_add,Int.cast_ite,Int.cast_zero]

theorem kernel_cast (l : List (Link n)) (u : ℤ) (σ τ : Spin n) :
    (kernel l u σ τ:ℝ) = (if σ = τ then (u:ℝ) else 0) - matrix l σ τ := by
  rw [kernel,Int.cast_sub,matrix_formula,Int.cast_ite,Int.cast_zero]

theorem kernel_separate (l : List (Link n)) (u : ℤ) (h : charge σ ≠ charge τ) :
    kernel l u σ τ = 0 := by
  have hd : σ ≠ τ := fun e => h (congrArg _ e)
  have hn (x y : Fin n) : τ ≠ Diag.flip x y σ :=
    fun e => h (by rw [e,charge_flip])
  induction l with
  | nil => simp [kernel,hd]
  | cons a l ih =>
    simp only [kernel,localTerm,List.map_cons,List.sum_cons,ite_eq_right hd,ite_eq_right (hn a.x a.y),
      ite_self,zero_add] at ih ⊢
    exact ih

theorem cost {m : Table (Fin n)} (hm : m ∈ ensembles (Fin n)) (he : 0 ≤ ε)
    (h : Close (fun _ => True) (kernel l u) ε) :
    value l m ≤ (u:ℝ) + ε*2^n := by
  obtain ⟨B,hB,hR⟩ := h
  let A : RealOp (Fin n) := Matrix.of B
  have ha : 0 ≤ Sector.expect m A := by
    simpa [A] using hB (ensemble_family hm) (fun _ => 1) id
  let C : RealOp (Fin n) := diagonal fun _ => (u:ℝ)
  have hr := Sector.residual hm (matrix l + A) C he fun i j => by
    have ee := hR i j trivial trivial
    rw [kernel_cast] at ee
    rw [Matrix.add_apply,show A i j = B i j from rfl,
      show C i j = if i=j then (u:ℝ) else 0 from Matrix.diagonal_apply ..]
    rwa [show matrix l i j+B i j-(if i=j then (u:ℝ) else 0) =
        -(((if i=j then (u:ℝ) else 0)-matrix l i j)-B i j) by ring,abs_neg]
  rw [Sector.expect_add,Sector.read hm,show Sector.expect m C = (u:ℝ) from
    (Sector.expect_diag _ _).trans (mean_const hm _),show Fintype.card (Config (Fin n)) = 2^n by simp [Config]] at hr
  push_cast at hr
  linarith only [hr,ha]

end Fold
end FrustratedXXZ
