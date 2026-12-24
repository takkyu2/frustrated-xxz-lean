module

public import J1J2.MosaicTree

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}

open Stencil

variable {w z : ℕ}


def increasing (k : ℕ) : Bucket → Bool
  | [] => true
  | a::t => Nat.ble k a.bits && increasing (a.bits+1) t

theorem increasing_spec {b : Bucket} (h : increasing k b) :
    b.Nodup ∧ ∀ a ∈ b, k ≤ a.bits := by
  induction b generalizing k with
  | nil => simp
  | cons u b ih =>
    simp only [increasing,Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨hd,hs⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hu => (Nat.not_succ_le_self _) (hs u hu),hd⟩,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.1
    exact h.1.trans ((Nat.le_succ _).trans (hs a ha))

namespace Tree

def sorted : Tree → Bool
  | .leaf _ _ b => increasing 0 b
  | .fork _ l r => l.sorted && r.sorted

theorem separated {t : Tree} {lo hi : ℕ} (h : ready n w lo hi t) (hs : t.sorted) :
    t.list.Nodup ∧ ∀ a ∈ t.list, lo ≤ a.tag.x ∧ a.tag.x < hi := by
  induction t generalizing lo hi with
  | leaf x mask b =>
    rw [ready,decide_eq_true_eq] at h
    refine ⟨List.Nodup.map_on ?_ (increasing_spec (k:=0) hs).1,?_⟩
    · rintro ⟨az,aw⟩ _ ⟨bz,bw⟩ _ he
      simp_all only [Term.mk.injEq,Mask.mk.injEq,true_and]
    intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨h.1,h.2.1⟩
  | fork k l r il ir =>
    simp only [ready,sorted,Bool.and_eq_true,Nat.ble_eq] at h hs
    obtain ⟨⟨⟨hl,hu⟩,hla⟩,hra⟩ := h
    obtain ⟨dl,el⟩ := il hla hs.1
    obtain ⟨dr,er⟩ := ir hra hs.2
    rw [list,List.nodup_append]
    refine ⟨⟨dl,dr,?_⟩,?_⟩
    · rintro a ha _ hr rfl
      exact not_lt_of_ge (er _ hr).1 (el _ ha).2
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact ⟨(el _ ha).1,(el _ ha).2.trans_le hu⟩
    exact ⟨hl.trans (er _ ha).1,(er _ ha).2⟩

def holds (a : Term) : Tree → Bool
  | .leaf x _ b =>
    (a.tag.x == x) && b.any fun v => (a.tag.z == v.bits) && decide (a.weight = v.weight)
  | .fork k l r => bif Nat.blt a.tag.x k then holds a l else holds a r

theorem contains {a : Term} {t : Tree} (h : t.holds a) : a ∈ t.list := by
  induction t with
  | leaf x m b =>
    simp only [holds,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,decide_eq_true_eq] at h
    obtain ⟨h1,v,hv,h2,h3⟩ := h
    refine List.mem_map.mpr ⟨v,hv,?_⟩
    rw [← h1,← h2,← h3]
  | fork k l r il ir =>
    rw [list,List.mem_append]
    simp only [holds,Bool.cond_eq_ite] at h
    split at h
    · exact Or.inl (il h)
    exact Or.inr (ir h)

def checkAll (f : Term → Bool) : Tree → Bool
  | .leaf x _ b => b.all (fun v => f ⟨⟨x,v.bits⟩,v.weight⟩)
  | .fork _ l r => l.checkAll f && r.checkAll f

theorem checked {t : Tree} {f : Term → Bool} (h : checkAll f t) :
    ∀ a ∈ t.list, f a = true := by
  induction t with
  | leaf x m b =>
    rw [checkAll,List.all_eq_true] at h
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact h _ hv
  | fork k l r il ir =>
    rw [checkAll,Bool.and_eq_true] at h
    intro a ha
    rcases List.mem_append.mp ha with h'|h'
    · exact il h.1 _ h'
    exact ir h.2 _ h'

def mirrored (p : Mirror n) (t : Tree) : Bool :=
  t.checkAll (fun a => t.holds (a.reflect p))

theorem fixed {t : Tree} (p : Mirror n) (hw : 0 < w) (h : ready n w 0 (2^n) t)
    (hs : t.sorted) (hm : t.mirrored p) : Fixed t.list p := by
  have hv := (ready_spec hw h).1
  apply List.Perm.symm
  apply List.Subperm.perm_of_length_le _ (by simp)
  apply (separated h hs).1.subperm
  intro a ha
  refine List.mem_map.mpr ⟨a.reflect p, contains (checked hm a ha), ?_⟩
  dsimp only [Term.reflect,Mask.image]
  rw [map_back p (hv a ha).1.1,map_back p (hv a ha).1.2]

end Tree

end Mosaic
end FrustratedXXZ
