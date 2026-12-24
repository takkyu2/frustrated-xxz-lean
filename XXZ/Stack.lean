module

public import XXZ.SeriesBound

/-!
# A time schedule for powers of a single ordered product
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Finset

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
  {T : Op X} {n : ℕ}

abbrev Grid (n : ℕ) (I : Type) := Fin n × I

def time (p : Grid n I) : ℕ := p.1.val

def block (A : I → Op X) := (univ.toList.map A).prod

def floorSet (n : ℕ) (I : Type) [Fintype I] (r : ℕ) : Finset (Grid n I) :=
  univ.filter (fun a => time a < r)

omit [DecidableEq I] in
@[simp] theorem in_floor (a : Grid n I) (r : ℕ) : a ∈ floorSet n I r ↔ time a < r := by
  simp [floorSet]

def level (r : Fin n) (l : List I) : Finset (Grid n I) :=
  l.toFinset.image (fun i => (r,i))

omit [Fintype I] in
@[simp] theorem in_level (a : Grid n I) (r : Fin n) (l : List I) :
    a ∈ level r l ↔ a.1 = r ∧ a.2 ∈ l := by
  obtain ⟨x,i⟩ := a
  simp [level,eq_comm,and_comm]

omit [Fintype I] in
theorem at_level (T : Op X) (r : Fin n) (l : List I) (hl : l.Nodup) :
    Schedule T time r r (level r l) (fun A => (l.map (fun i => A (r,i))).prod) := by
  induction l with
  | nil => simpa [level] using (Schedule.wait (T := T) (τ := time (n := n) (I := I)) r.val 0)
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have he := (Schedule.slot (T := T) (τ := time (n := n) (I := I)) (r,i)).join (ih hl) (by simp [hi])
    have hh : level r (i::l) = {(r,i)} ∪ level r l := by simp [level]
    rw [hh]
    simpa only [List.map_cons,List.prod_cons,time] using he

theorem stack_to (T : Op X) (I : Type) [Fintype I] [DecidableEq I] (r : ℕ) (hr : r ≤ n) :
    ∃ U, Schedule T time 0 r (floorSet n I r) U ∧
    ∀ A : I → Op X, U (fun i => A i.2) = (block A*T)^r := by
  induction r with
  | zero =>
    refine ⟨fun _ => 1,?_,fun _ => (pow_zero _).symm⟩
    simpa [floorSet] using Schedule.wait (T := T) (τ := time (n := n) (I := I)) 0 0
  | succ r ih =>
    obtain ⟨U,hu,he⟩ := ih (by omega)
    let j : Fin n := ⟨r,hr⟩
    let l := (univ : Finset I).toList
    have hs := at_level T j l univ.nodup_toList
    have hd : Disjoint (floorSet n I r) (level j l) := by
      refine disjoint_left.mpr fun a ha hb => ?_
      rw [in_floor,time,((in_level _ _ _).mp hb).1] at ha
      exact (lt_irrefl _ ha)
    have hh := (hu.join hs hd).join (Schedule.wait (T := T) (τ := time) r 1) (disjoint_empty_right _)
    have hq : floorSet n I r ∪ level j l ∪ ∅ = floorSet n I (r+1) := by
      ext a
      simp only [union_empty,mem_union,in_floor,in_level,l,mem_toList,mem_univ,and_true,time]
      rw [Fin.ext_iff]
      change _ ∨ _ = r ↔ _
      omega
    rw [hq] at hh
    refine ⟨_,hh,fun A => ?_⟩
    dsimp only
    rw [he,pow_one,pow_succ,mul_assoc]
    rfl

theorem stack (T : Op X) (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    ∃ U : (Grid n I → Op X) → Op X, Schedule T time 0 n univ U ∧
    ∀ A : I → Op X, U (fun i => A i.2) = (block A*T)^n := by
  have he : floorSet n I n = univ := by
    ext a
    simp [time,a.1.isLt]
  rw [← he]
  exact stack_to T I n le_rfl

end XY.Square.Upper
