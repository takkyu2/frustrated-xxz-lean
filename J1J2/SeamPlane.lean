module

public import J1J2.SeamStack

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

abbrev Row := Fin 4
abbrev Panel := Slice Row 2
abbrev Plate := Panel × Bool
abbrev Patch := Fin 2 × Fin 5

def base (j : ℤ) (b : Bool) := if b then j+1 else j
def color (j : ℤ) := decide (j%2=1)

def board : Cell ↪ (Line Row × ℤ) × Bool where
  toFun p := (((p.1,⟨(p.2%4).toNat,by omega⟩),p.2/4),color (p.2/4))
  inj' := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    have eq : ((x,(y%4).toNat),y/4) = ((u,(v%4).toNat),v/4) :=
      congrArg (fun p => ((p.1.1.1,p.1.1.2.val),p.1.2)) h
    simp at eq
    exact Prod.ext eq.1.1 (by dsimp; omega)

def slab (x j : ℤ) : Plate ↪ Cell where
  toFun p := (x+p.1.1.val,4*base j p.2+p.1.2.val)
  inj' := by
    rintro ⟨⟨a,b⟩,u⟩ ⟨⟨c,d⟩,v⟩ h
    have h₁ : x+a.val = x+c.val := congrArg Prod.fst h
    have h₂ : 4*base j u+b.val = 4*base j v+d.val := congrArg Prod.snd h
    refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) ?_ <;>
      cases u <;> cases v <;> simp [base] at * <;> omega

theorem board_slab (x j : ℤ) (p : Panel) (b : Bool) :
    board (slab x j (p,b)) =
      ((place x 2 p,base j b),b != color j) := by
  have h₁ : (4*base j b+p.2.val)/4 = base j b := by omega
  have h₂ : (⟨((4*base j b+p.2.val)%4).toNat,by omega⟩ : Row) = p.2 := by ext; dsimp; omega
  have h₃ : color (base j b) = (b != color j) := by
    by_cases h : j%2 = 1
    · have ht : (j+1)%2 ≠ 1 := by omega
      cases b <;> simp [color,base,h,ht]
    have ht : (j+1)%2 = 1 := by omega
    cases b <;> simp [color,base,h,ht]
  change (((x+p.1.val,(⟨((4*base j b+p.2.val)%4).toNat,by omega⟩ : Row)),(4*base j b+p.2.val)/4),
      color ((4*base j b+p.2.val)/4)) = _
  rw [h₁,h₂,h₃]
  rfl

variable {d k : Type} [Fintype k] [Fintype d] [DecidableEq d]
variable {K : k → Config Row → Strip.Mat d} {ρ : Strip.Mat d}

theorem plane_of_strips (h : Strip.Flow K ρ ρ) (hd : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ ω : State, Valid ω ∧ ∀ x j, pull (slab x j) ω =
      productState (finite K ρ 2) (finite K ρ 2) := by
  obtain ⟨m,hm,hm'⟩ := infinite_strip h hd ht
  obtain ⟨u,hu,hu'⟩ := parallel hm
  refine ⟨pull board (productState u u),(hu.product hu).restrict _,?_⟩
  intro x j
  rw [pull_comp]
  apply pair_pull _ (fun b => (place x 2).trans (track (base j b))) (color j) (board_slab x j)
  intro b
  rw [← pull_comp,hu',hm']

end Seam

end FrustratedXXZ
