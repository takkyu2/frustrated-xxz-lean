module

public import J1J2.DoubleScale

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Trial.Double

open XY XY.Square XY.Square.RotorBox Matrix Finset

variable {n : ℕ} {ι X : Type} [Fintype X] {e : Fin n ↪ X}
  {A B C : Op X} {u v : Bool}

variable [Fintype ι] {l k : List (Wire n)} {g f : Bipart ι X} {i : ι} {a : Wire n}

omit [Fintype X] in
theorem size (hl : Live e g l) (hn : l.Nodup) : (ports e g l).card = l.length := by
  induction l with
  | nil =>
    rw [show ports e g [] = ∅ by ext; simp [mem_ports],card_empty,List.length_nil]
  | cons a l ih =>
    obtain ⟨i,hi⟩ := hl a (List.mem_cons_self ..)
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hn
    rw [hi.cons,card_insert_of_notMem (hi.tail hn),ih hl.tail ht,List.length_cons]

def touch (l : List (Wire n)) (v : Fin n) :=
  l.filter fun a => a.1 == v || a.2 == v

def incidentSet (g : Bipart ι X) (x : X) :=
  univ.filter fun i => g.src i = x ∨ g.dst i = x

def Four (g : Bipart ι X) := ∀ x : X, (incidentSet g x).card = 4

def Covered (e : Fin n ↪ X) (g : Bipart ι X) (l : List (Wire n)) (v : Fin n) :=
  ∀ i, i ∉ ports e g l → g.src i ≠ e v ∧ g.dst i ≠ e v

omit [Fintype X] in
theorem saturated (hl : Live e g l) (hn : l.Nodup) (hd : Four g) {v : Fin n}
    (ht : (touch l v).length = 4) : Covered e g l v := by
  have hf : Live e g (touch l v) := by
    intro a ha
    exact hl a (List.mem_filter.mp ha).1
  have hsub : ports e g (touch l v) ⊆ incidentSet g (e v) := by
    intro i hi
    obtain ⟨a,ha,hi⟩ := mem_ports.mp hi
    simp only [touch,List.mem_filter,Bool.or_eq_true,beq_iff_eq] at ha
    simp [incidentSet,hi.1,hi.2,e.injective.eq_iff,ha.2]
  have he := eq_of_subset_of_card_le hsub
    (le_of_eq (by rw [hd,size hf (hn.filter _),ht]))
  intro i hi
  have h : i ∉ incidentSet g (e v) := by
    rw [← he]
    intro hj
    obtain ⟨a,ha,hj⟩ := mem_ports.mp hj
    exact hi (mem_ports.mpr ⟨a,(List.mem_filter.mp ha).1,hj⟩)
  simpa [incidentSet,not_or] using h

omit [Fintype ι] in
theorem independent {x : X} (h : g.src i ≠ x) (k : g.dst i ≠ x) :
    Commute (pauliX x) (g.circuit.P i) ∧ Commute (skewY x) (g.circuit.P i) ∧
      Commute (pauliZ x) (g.circuit.P i) := by
  exact ⟨(x_y h.symm).mul_right (x_x _ _),(y_y _ _).mul_right (x_y k).symm,
    (z_y h.symm).mul_right (z_x k.symm)⟩

end FrustratedXXZ.Trial.Double
