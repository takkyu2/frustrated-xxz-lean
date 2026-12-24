module

public import J1J2.DoubleWire

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Trial.Double

open XY XY.Square XY.Square.RotorBox Matrix Finset

variable {n : ℕ} {ι X : Type} [Fintype X] {e : Fin n ↪ X}
  {A B C : Op X} {u v : Bool}

variable [Fintype ι] {l : List (Wire n)} {g : Bipart ι X} {i : ι} {a : Wire n}

def Matches (g : Bipart ι X) (e : Fin n ↪ X) (i : ι) (a : Wire n) :=
  g.src i = e a.1 ∧ g.dst i = e a.2

def Live (e : Fin n ↪ X) (g : Bipart ι X) (l : List (Wire n)) :=
  ∀ a ∈ l, ∃ i, Matches g e i a

def ports (e : Fin n ↪ X) (g : Bipart ι X) (l : List (Wire n)) :=
  univ.filter fun i => ∃ a ∈ l, Matches g e i a

omit [Fintype X] [Fintype ι] in
theorem Matches.link (h : Matches g e i a) {b : Wire n} (k : Matches g e i b) : a = b :=
  Prod.ext (e.injective (h.1.symm.trans k.1)) (e.injective (h.2.symm.trans k.2))

omit [Fintype X] [Fintype ι] in
theorem Matches.edge (h : Matches g e i a) {j : ι} (k : Matches g e j a) : i = j :=
  g.unique (h.1.trans k.1.symm) (h.2.trans k.2.symm)

omit [Fintype ι] in
theorem Matches.gate (h : Matches g e i a) : g.circuit.P i = generator e a := by
  change skewY (g.src i) * pauliX (g.dst i) = _
  rw [h.1,h.2]
  rfl

omit [Fintype X] in
theorem mem_ports : i ∈ ports e g l ↔ ∃ a ∈ l, Matches g e i a := by simp [ports]

omit [Fintype X] in
theorem Matches.tail (h : Matches g e i a) (hn : a ∉ l) : i ∉ ports e g l := by
  intro hh
  obtain ⟨b,hb,k⟩ := mem_ports.mp hh
  exact hn ((h.link k).symm ▸ hb)

omit [Fintype X] in
theorem Matches.cons (h : Matches g e i a) (l : List (Wire n)) :
    ports e g (a::l) = insert i (ports e g l) := by
  ext j
  rw [mem_ports,mem_insert,mem_ports]
  constructor
  · rintro ⟨b,hb,k⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · exact Or.inl (k.edge h)
    exact Or.inr ⟨b,hb,k⟩
  rintro (rfl | ⟨b,hb,k⟩)
  · exact ⟨a,List.mem_cons_self ..,h⟩
  exact ⟨b,List.mem_cons_of_mem _ hb,k⟩

omit [Fintype X] [Fintype ι] in
theorem Live.tail (h : Live e g (a::l)) : Live e g l :=
  fun b hb => h b (List.mem_cons_of_mem a hb)

end FrustratedXXZ.Trial.Double
