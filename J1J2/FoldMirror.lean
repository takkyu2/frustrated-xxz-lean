module

public import J1J2.FoldSpin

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

/-- Geometric reflection of the finite window, inducing an involution on configuration bit strings. -/
structure Mirror (n : ℕ) where
  act : Fin n → Fin n
  inv : Function.Involutive act

namespace Mirror

variable (p q : Mirror n)

def perm (σ : Spin n) : Spin n := σ ∘ p.act

theorem invol : Function.Involutive p.perm := by
  intro i
  funext x
  simp only [perm,Function.comp_apply,p.inv x]

theorem comm (h : Function.Commute p.act q.act) : Function.Commute p.perm q.perm := by
  intro i
  funext x
  simp only [perm,Function.comp_apply,h x]

theorem comm_turn : Function.Commute p.perm turn := fun _ => rfl

def relabel (a : Link n) : Link n :=
  ⟨p.act a.x,p.act a.y,a.t,a.z,fun h => a.ne (p.inv.injective h)⟩

theorem transport (a b i : Fin n) :
    p.act (Equiv.swap a b i) = Equiv.swap (p.act a) (p.act b) (p.act i) := by
  by_cases ha : i = a
  · rw [ha,Equiv.swap_apply_left,Equiv.swap_apply_left]
  by_cases hb : i = b
  · rw [hb,Equiv.swap_apply_right,Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb,Equiv.swap_apply_of_ne_of_ne
    (show p.act i ≠ p.act a from fun h => ha (p.inv.injective h))
    (show p.act i ≠ p.act b from fun h => hb (p.inv.injective h))]

theorem cost (σ τ : Spin n) (a : Link n) :
    localTerm (p.perm σ) (p.perm τ) a = localTerm σ τ (p.relabel a) := by
  have he : Diag.flip a.x a.y (p.perm σ) = p.perm (Diag.flip (p.act a.x) (p.act a.y) σ) := by
    funext i
    exact congrArg σ (p.transport a.x a.y i)
  simp only [localTerm,he,p.invol.injective.eq_iff,relabel]
  rfl

def stamp (a : Link n) := (a.x.val,a.y.val,a.t,a.z)
theorem stamp_inj : Function.Injective (stamp (n:=n)) := by
  rintro ⟨i,j,t,z,hi⟩ ⟨i',j',t',z',hi'⟩ he
  simp only [stamp,Prod.mk.injEq] at he
  obtain ⟨a,b,c,d⟩ := he
  cases Fin.ext a
  cases Fin.ext b
  subst t' z'
  rfl

def Maintains (l : List (Link n)) := (l.map p.relabel).map stamp |>.Perm (l.map stamp)

instance (l : List (Link n)) : Decidable (p.Maintains l) := by unfold Maintains; infer_instance

theorem stable (hh : p.Maintains l) (u : ℤ) :
    Invariant (kernel l u) p.perm := by
  have hp (f : Link n → ℤ) : ((l.map p.relabel).map f).sum = (l.map f).sum := by
    let g := Function.extend stamp f (fun _ => 0)
    have ha : g ∘ stamp = f := funext fun i => stamp_inj.extend_apply f (fun _ => 0) i
    have hz := (List.Perm.map g hh).sum_eq
    rw [List.map_map,ha,List.map_map,List.map_map,ha] at hz
    rwa [List.map_map]
  have he (σ τ : Spin n) : kernel l u (p.perm σ) (p.perm τ) = kernel l u σ τ := by
    have heq : localTerm (p.perm σ) (p.perm τ) = (localTerm σ τ) ∘ p.relabel :=
      funext (p.cost σ τ)
    rw [kernel,kernel,heq,← List.map_map,hp]
    simp only [p.invol.injective.eq_iff]
  intro i j
  simpa only [p.invol j] using he i (p.perm j)

end Mirror

end Fold
end FrustratedXXZ
