module

public import J1J2.MosaicMajorant
public import J1J2.MosaicLetter
public import J1J2.DiamondFacet

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {ω : State} {K t g : ℝ}


open Diamond Stencil TorusFee TorusFee.Harmonic Auxiliary

variable {w r : ℕ}


def turnAt (θ : Fin 8) (x : Cell) : Cell := (Crown.orbit x)[θ.val]'θ.isLt

theorem turn_sub (θ : Fin 8) (x y : Cell) :
    turnAt θ (x-y) = turnAt θ x - turnAt θ y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  fin_cases θ <;> ext <;> norm_num [turnAt,Crown.orbit,Prod.mk_sub_mk] <;> ring

theorem turn_injective (θ : Fin 8) : Function.Injective (turnAt θ) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  fin_cases θ <;> norm_num [turnAt,Crown.orbit] at h ⊢ <;> tauto

theorem turn_mean {f : Cell → ℝ} (he : ∀ x, f (-x) = f x) (x : Cell) :
    ∑ θ, f (turnAt θ x) = 8 * Harmonic.mean f x := by
  rcases x with ⟨a,b⟩
  have h (i j : ℤ) : f (-i,-j) = f (i,j) := he (i,j)
  have h1 := h a (-b)
  have h2 := h b (-a)
  rw [neg_neg] at h1 h2
  norm_num [Fin.sum_univ_succ,turnAt,Crown.orbit,Harmonic.mean]
  linarith only [h a b,h b a,h1,h2]

theorem loc_injective (w : ℕ) : Function.Injective (loc w) := by
  intro i j he
  simp only [loc,Prod.mk.injEq,Nat.cast_inj] at he
  apply Fin.ext
  rw [← Nat.div_add_mod i.val (w+1),he.1,he.2,Nat.div_add_mod]

structure Grid (w : ℕ) where
  addr : Node ↪ Fin (Count w)
  shift : Cell
  sites : ∀ i, loc w (addr i) - shift = site i

namespace Grid

variable (c : Grid w)

def box (θ : Fin 8) : Fin (Count w) ↪ Cell :=
  ⟨fun i => turnAt θ (loc w i-c.shift),fun _ _ h =>
    loc_injective w (sub_left_inj.mp (turn_injective θ h))⟩

@[simp] theorem at_site (θ : Fin 8) (i : Node) :
    c.box θ (c.addr i) = place θ i := by
  change turnAt θ (loc w (c.addr i)-c.shift) = _
  rw [c.sites]
  rfl

theorem shell_eq {f : Cell → ℝ} (he : ∀ x, f (-x) = f x)
    (a : Fin r → Fin (Count w) → ℝ) :
    ∑ θ, ∑ u, shape f (c.box θ) (a u) = 8 * Harmonic.shell (loc w) a a f := by
  have ht (θ) (i j : Fin (Count w)) :
      c.box θ j-c.box θ i = turnAt θ (loc w j-loc w i) := by
    change turnAt θ _ - turnAt θ _ = _
    rw [← turn_sub,sub_sub_sub_cancel_right]
  unfold shape
  rw [sum_comm]
  simp only [Harmonic.shell,Fintype.sum_prod_type,Harmonic.amplitude,Harmonic.displacement,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  simp only [ht,turn_mean he]
  ring

end Grid

end Mosaic
end FrustratedXXZ
