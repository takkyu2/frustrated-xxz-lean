module

public import J1J2.PeelPair

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.RotorBox Matrix Finset


namespace Trial

variable {ι X : Type} [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]
  {C : Circuit ι X} {g : Bipart ι X} {a b c d : ι} {z w p q : X} {A B M : Op X} {S : Finset ι}

def incident (g : Bipart ι X) (p q : X) := univ.filter fun i => g.src i = p ∨ g.src i = q

omit [Fintype X] [DecidableEq ι] in
@[simp] theorem at_root {i : ι} : i ∈ incident g p q ↔ g.src i = p ∨ g.src i = q := by
  simp [incident]

def linked (g : Bipart ι X) (p z : X) := ∃ i, g.src i = p ∧ g.dst i = z

structure Corner (g : Bipart ι X) (p q : X) where
  a : ι
  b : ι
  c : ι
  d : ι
  ne : p ≠ q
  sa : g.src a = p
  sb : g.src b = q
  sc : g.src c = p
  sd : g.src d = q
  ab : g.dst a = g.dst b
  cd : g.dst c = g.dst d
  ac : g.dst a ≠ g.dst c
  common : ∀ z, linked g p z → linked g q z → z = g.dst a ∨ z = g.dst c

structure Leaf (g : Bipart ι X) (C : Circuit ι X) : Prop where
  hit : ∀ i, Anti (pauliZ (g.dst i)) (C.P i)
  miss : ∀ i j, g.dst i ≠ g.dst j → Commute (pauliZ (g.dst i)) (C.P j)

namespace Corner

variable (k : Corner g p q)

def rest := incident g p q \ {k.a,k.b,k.c,k.d}

omit [Fintype X] in
theorem at_rest {i : ι} : i ∈ k.rest ↔
    i ∈ incident g p q ∧ g.dst i ≠ g.dst k.a ∧ g.dst i ≠ g.dst k.c := by
  have h1 : g.dst k.b = g.dst k.a := k.ab.symm
  have h2 : g.dst k.d = g.dst k.c := k.cd.symm
  rw [rest,Finset.mem_sdiff]
  refine and_congr_right fun hi => ?_
  simp only [mem_insert,mem_singleton]
  constructor
  · intro hn
    rcases at_root.mp hi with h|h
    · exact ⟨fun ha => hn (.inl (g.unique (h.trans k.sa.symm) ha)),
        fun hc => hn (.inr (.inr (.inl (g.unique (h.trans k.sc.symm) hc))))⟩
    exact ⟨fun ha => hn (.inr (.inl (g.unique (h.trans k.sb.symm) (ha.trans k.ab)))),
      fun hc => hn (.inr (.inr (.inr (g.unique (h.trans k.sd.symm) (hc.trans k.cd)))))⟩
  rintro ⟨ha,hc⟩ (rfl|rfl|rfl|rfl) <;> contradiction

omit [Fintype X] in
theorem full :
    insert k.a (insert k.b (insert k.c (insert k.d k.rest))) = incident g p q := by
  have ha : k.a ∈ incident g p q := at_root.mpr (.inl k.sa)
  have hb : k.b ∈ incident g p q := at_root.mpr (.inr k.sb)
  have hc : k.c ∈ incident g p q := at_root.mpr (.inl k.sc)
  have hd : k.d ∈ incident g p q := at_root.mpr (.inr k.sd)
  ext i
  simp only [rest,mem_insert,Finset.mem_sdiff,mem_singleton]
  grind

omit [Fintype X] in
theorem single {i j : ι} (hi : i ∈ k.rest) (hj : j ∈ k.rest) (hne : j ≠ i) :
    g.dst i ≠ g.dst j := by
  obtain ⟨hi,h1,h2⟩ := k.at_rest.mp hi
  have hm := (k.at_rest.mp hj).1
  intro he
  have hh := k.common (g.dst i)
  rcases at_root.mp hi with a|a <;> rcases at_root.mp hm with b|b
  · exact hne (g.unique (b.trans a.symm) he.symm)
  · exact (hh ⟨i,a,rfl⟩ ⟨j,b,he.symm⟩).elim h1 h2
  · exact (hh ⟨j,b,he.symm⟩ ⟨i,a,rfl⟩).elim h1 h2
  exact hne (g.unique (b.trans a.symm) he.symm)

theorem witness (h : Leaf g C) (he : ∀ i, Commute (pauliZ (g.dst i)) A) :
    C.Witness k.rest A :=
  fun i hi => ⟨g.dst i,h.hit i,he i,fun j hj hne => h.miss i j (k.single hi hj hne)⟩

omit [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι] in
theorem split_src {i j : ι} (a : g.src i = p) (b : g.src j = q) (hn : p ≠ q) : i ≠ j :=
  fun h => hn (a.symm.trans ((congrArg g.src h).trans b))

theorem right_pair (h : Leaf g C) : Pair C k.rest k.c k.d (g.dst k.c) := by
  refine ⟨split_src k.sc k.sd k.ne,fun hi => (k.at_rest.mp hi).2.2 rfl,
    fun hi => (k.at_rest.mp hi).2.2 k.cd.symm,h.hit _,?_,fun i hi =>
      h.miss _ _ (k.at_rest.mp hi).2.2.symm⟩
  rw [k.cd]
  exact h.hit _

theorem left_pair (h : Leaf g C) :
    Pair C (insert k.c (insert k.d k.rest)) k.a k.b (g.dst k.a) := by
  have hx (i) (hi : i ∈ insert k.c (insert k.d k.rest)) : g.dst k.a ≠ g.dst i := by
    rcases mem_insert.mp hi with rfl|hi
    · exact k.ac
    rcases mem_insert.mp hi with rfl|hi
    · rw [← k.cd]
      exact k.ac
    exact (k.at_rest.mp hi).2.1.symm
  refine ⟨split_src k.sa k.sb k.ne,fun hi => hx _ hi rfl,fun hi => hx _ hi k.ab,
    h.hit _,?_,fun i hi => h.miss _ _ (hx i hi)⟩
  rw [k.ab]
  exact h.hit _

theorem card (h : Leaf g C) (hr : g.Regular) : k.rest.card = 4 := by
  have hi : incident g p q = g.left k.a ∪ g.left k.b := by
    ext i
    rw [at_root,mem_union,g.mem_left,g.mem_left,k.sa,k.sb,eq_comm (a:=p),eq_comm (a:=q)]
  have hd : Disjoint (g.left k.a) (g.left k.b) := by
    apply disjoint_left.mpr
    intro i ha hb
    exact k.ne (k.sa.symm.trans ((g.mem_left.mp ha).trans
      ((g.mem_left.mp hb).symm.trans k.sb)))
  have hc := congrArg Finset.card k.full
  have h1 := k.left_pair h
  have h2 := k.right_pair h
  rw [hi,card_union_of_disjoint hd,hr.l,hr.l,card_insert_of_notMem (by simp [h1.neq,h1.left]),
    card_insert_of_notMem h1.right,card_insert_of_notMem (by simp [h2.neq,h2.left]),
    card_insert_of_notMem h2.right] at hc
  omega

end Corner

end Trial
end FrustratedXXZ
