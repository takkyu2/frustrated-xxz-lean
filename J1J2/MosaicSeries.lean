module

public import J1J2.MosaicMask

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}


structure Term where
  tag : Mask
  weight : ℤ
deriving DecidableEq

abbrev Series := List Term

def Term.price (σ τ : Spin n) (a : Term) := a.weight * a.tag.entry σ τ
def Term.reflect (p : Mirror n) (a : Term) := Term.mk (a.tag.image p) a.weight

def raw (l : Series) (σ τ : Spin n) := (l.map (Term.price σ τ)).sum
def cell (l : Series) (σ τ : Spin n) :=
  if Fold.charge σ = Fold.charge τ then raw l σ τ else 0

def Valid (l : Series) (n : ℕ) := ∀ a ∈ l, a.tag.admissible n

instance (a : Mask) (n : ℕ) : Decidable (a.admissible n) := by
  unfold Mask.admissible
  infer_instance

instance (l : Series) (n : ℕ) : Decidable (Valid l n) := by
  unfold Valid
  infer_instance

variable {l : Series}

theorem Valid.reversed (h : Valid l n) (σ τ : Spin n) :
    cell l σ τ = cell l τ σ := by
  have he : l.map (Term.price σ τ) = l.map (Term.price τ σ) := by
    refine List.map_congr_left fun a ha => ?_
    rw [Term.price,Term.price,a.tag.reversed (h a ha)]
  exact if_congr eq_comm (by rw [raw,raw,he]) rfl

theorem Valid.inverted (h : Valid l n) (σ τ : Spin n) :
    cell l (turn σ) (turn τ) = cell l σ τ := by
  have he : l.map (Term.price (turn σ) (turn τ)) = l.map (Term.price σ τ) := by
    refine List.map_congr_left fun a ha => ?_
    rw [Term.price,Term.price,a.tag.inverted (h a ha)]
  have ht : Fold.charge (turn σ) = Fold.charge (turn τ) ↔
      Fold.charge σ = Fold.charge τ := by
    have h1 := turn_charge σ
    have h2 := turn_charge τ
    omega
  exact if_congr ht (by rw [raw,raw,he]) rfl

theorem charge_perm (p : Mirror n) (σ : Spin n) :
    Fold.charge (p.perm σ) = Fold.charge σ :=
  Equiv.sum_comp (⟨p.act,p.act,p.inv,p.inv⟩ : Fin n ≃ Fin n) (fun i => (σ i).toNat)

def Fixed (l : Series) (p : Mirror n) := (l.map (Term.reflect p)).Perm l

instance (l : Series) (p : Mirror n) : Decidable (Fixed l p) := by
  unfold Fixed
  infer_instance

theorem Valid.respect (h : Valid l n) (p : Mirror n) (hp : Fixed l p) :
    Invariant (cell l) p.perm := by
  have he (σ τ : Spin n) : cell l (p.perm σ) (p.perm τ) = cell l σ τ := by
    have hx : l.map (Term.price (p.perm σ) (p.perm τ)) =
        (l.map (Term.reflect p)).map (Term.price σ τ) := by
      rw [List.map_map]
      refine List.map_congr_left fun a ha => ?_
      dsimp only [Term.price,Term.reflect,Function.comp_apply]
      exact congrArg _ (a.tag.reflected p (h a ha) σ τ)
    rw [cell,cell,charge_perm,charge_perm,raw,raw,hx,(List.Perm.map _ hp).sum_eq]
  intro i j
  simpa only [p.invol j] using he i (p.perm j)

theorem Valid.frames (h : Valid l n) {p r : Mirror n} {hc : Function.Commute p.act r.act}
    (hp : Fixed l p) (hr : Fixed l r) (q : ℕ) :
    Respects (mirrors p r hc q) (cell l) := by
  unfold mirrors
  split
  · refine ⟨h.reversed,h.respect p hp,h.respect r hr,?_⟩
    intro i j
    simpa only [turn_invol j] using h.inverted i (turn j)
  exact ⟨h.reversed,h.respect p hp,h.respect r hr,fun _ _ => rfl⟩

end Mosaic
end FrustratedXXZ
