module

public import J1J2.CornerRead

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.RotorBox Matrix Finset


namespace Trial

variable {L : ℕ} {x y : Site L} {a : Bool} {r : Rotor}

def move (b axis : Bool) := if b then -(step axis) else step axis
def side (a : Bool) := move a true
def Reach (x y : Site L) := ∃ b axis, y = x + project L (move b axis)
def OnEdge (x y : Site L) := ∃ i : Edge L,
    (i.1 = x ∧ tip i = y) ∨ (i.1 = y ∧ tip i = x)

theorem neg_project (L) (v) : project L (-v) = -project L v := by simp [project]

theorem edge_iff : Reach x y ↔ OnEdge x y := by
  constructor
  · rintro ⟨b,d,rfl⟩
    cases b
    · exact ⟨(x,d),Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨(x + project L (move true d),d),Or.inr ⟨rfl,by simp [tip,move,neg_project]⟩⟩
  · rintro ⟨⟨i,d⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨false,d,rfl⟩
    exact ⟨true,d,by simp [tip,move,neg_project]⟩

theorem shade_move (ho : 2 ∣ L+3) (h : Reach x y) :
    shade ho y = shade ho x + 1 := by
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := edge_iff.mp h
  · exact shade_tip ho i
  rw [shade_tip]
  exact (show ∀ z : ZMod 2, z = z+1+1 by decide) _

theorem link_chess (ho : 2 ∣ L+3) (hx : shade ho x = 0) :
    linked (chess ho) x y ↔ Reach x y := by
  rw [edge_iff]
  constructor
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨i, (chess_ends ho i).imp (fun h => ⟨h.1.symm,h.2.symm⟩)
      (fun h => ⟨h.2.symm,h.1.symm⟩)⟩
  rintro ⟨i,hi⟩
  refine ⟨i,?_⟩
  have hn : shade ho ((chess ho).dst i) ≠ 0 := tail_odd ho i
  rcases chess_ends ho i with h|h <;> rcases hi with hi|hi <;> grind

theorem link_reverse (ho : 2 ∣ L+3) (hx : shade ho x ≠ 0) :
    linked (reverse (chess ho)) x y ↔ Reach x y := by
  rw [edge_iff]
  constructor
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨i, (chess_ends ho i).symm.imp (fun h => ⟨h.2.symm,h.1.symm⟩)
      (fun h => ⟨h.1.symm,h.2.symm⟩)⟩
  rintro ⟨i,hi⟩
  refine ⟨i,?_⟩
  change (chess ho).dst i = _ ∧ (chess ho).src i = _
  have hn : shade ho ((chess ho).src i) = 0 := lead_even ho i
  rcases chess_ends ho i with h|h <;> rcases hi with hi|hi <;> grind

theorem diag_eq (a : Bool) : diagStep a = step false + side a := by
  cases a <;> rfl

theorem four_edges (x : Site L) (a : Bool) :
    let y := x+project L (diagStep a)
    let z := x+project L (step false)
    let w := x+project L (side a)
    Reach x z ∧ Reach y z ∧ Reach x w ∧ Reach y w := by
  refine ⟨⟨false,false,rfl⟩,⟨!a,true,?_⟩,⟨a,true,rfl⟩,⟨true,false,?_⟩⟩
  · have he : move (!a) true = -side a := by cases a <;> simp [side,move]
    rw [he,neg_project,diag_eq,project_add]
    abel
  rw [diag_eq,project_add,show move true false = -step false from rfl,neg_project]
  abel

theorem shade_diag (ho : 2 ∣ L+3) (x : Site L) (a : Bool) :
    shade ho (x+project L (diagStep a)) = shade ho x := by
  have h := four_edges x a
  exact add_right_cancel ((shade_move ho h.2.1).symm.trans (shade_move ho h.1))

/-- Two nearest-neighbor steps from opposite corners of a plaquette meet only at the two shared corners. -/
theorem common_sites :
    ∀ a b c d e : Bool, move b c = diagStep a + move d e →
      move b c = step false ∨ move b c = side a := by
  decide +kernel

def Large (L : ℕ) := ∀ a,
    project L (diagStep a) ≠ 0 ∧ project L (step false) ≠ project L (side a) ∧
    ∀ b c d e, project L (move b c) = project L (diagStep a + move d e) →
      move b c = diagStep a + move d e

theorem large_limit : ∀ᶠ L in atTop, Large L := by
  apply eventually_all.mpr
  intro a
  have hu : ∀ᶠ L in atTop, ∀ b c d e,
      project L (move b c) = project L (diagStep a + move d e) →
      move b c = diagStep a + move d e :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => eventually_all.mpr fun _ => project_eventually_eq _ _
  filter_upwards [hu,project_eventually_eq (diagStep a) 0,
    project_eventually_eq (step false) (side a)] with L h1 h2 h3
  rw [project_zero] at h2
  exact ⟨mt h2 (by cases a <;> decide),mt h3 (by cases a <;> decide),h1⟩

theorem opposite_ne (h : Large L) (x : Site L) (a : Bool) :
    x ≠ x + project L (diagStep a) := by
  intro he
  exact (h a).1 (add_left_cancel (he.symm.trans (add_zero _).symm))

theorem square (h : Large L) (x : Site L) (a : Bool) (g : Bipart (Edge L) (Site L))
    (hp : ∀ z, linked g x z ↔ Reach x z)
    (hq : ∀ z, linked g (x+project L (diagStep a)) z ↔ Reach (x+project L (diagStep a)) z) :
    Nonempty (Corner g x (x+project L (diagStep a))) := by
  obtain ⟨h1,h2,h3,h4⟩ := four_edges x a
  obtain ⟨i,hi,hi'⟩ := (hp _).mpr h1
  obtain ⟨j,hj,hj'⟩ := (hq _).mpr h2
  obtain ⟨m,hm,hm'⟩ := (hp _).mpr h3
  obtain ⟨n,hn,hn'⟩ := (hq _).mpr h4
  refine ⟨⟨i,j,m,n,opposite_ne h x a,hi,hj,hm,hn,hi'.trans hj'.symm,hm'.trans hn'.symm,?_,?_⟩⟩
  · rw [hi',hm']
    exact fun he => (h a).2.1 (add_left_cancel he)
  intro z hc hd
  obtain ⟨b,c,rfl⟩ := (hp _).mp hc
  obtain ⟨d,e,he⟩ := (hq _).mp hd
  rw [add_assoc,← project_add] at he
  rcases common_sites a b c d e ((h a).2.2 _ _ _ _ (add_left_cancel he)) with he|he
  · exact Or.inl (by rw [hi',he])
  exact Or.inr (by rw [hm',he])

theorem diagonal_read (ho : 2 ∣ L+3) (h : Large L) (x : Site L) (a : Bool) (r : Rotor) :
    let ψ := (chess ho).circuit.state r univ
    let y := x + project L (diagStep a)
    if shade ho x = 0 then Read ψ x y (sharedSin r) 0 (sharedCos r)
    else Read ψ x y 0 (-sharedSin r) (sharedCos r) := by
  dsimp only
  split
  · rename_i hx
    have hy := (shade_diag ho x a).trans hx
    obtain ⟨k⟩ := square h x a (chess ho) (fun _ => link_chess ho hx)
      (fun _ => link_chess ho hy)
    exact left_read k (chess_regular ho) r
  rename_i hx
  have hy := (shade_diag ho x a).symm ▸ hx
  obtain ⟨k⟩ := square h x a (reverse (chess ho)) (fun _ => link_reverse ho hx)
    (fun _ => link_reverse ho hy)
  exact right_read k (chess_regular ho) r

theorem axial_read (ho : 2 ∣ L+3) (x : Site L) (a : Bool) (r : Rotor) :
    Read ((chess ho).circuit.state r univ) x (x+project L (step a))
      (-r.sin*r.cos^3) (-r.sin*r.cos^3) (r.cos^6) := by
  let i : Edge L := (x,a)
  have he : Read ((chess ho).circuit.state r univ) ((chess ho).src i) ((chess ho).dst i)
      (-r.sin*r.cos^3) (-r.sin*r.cos^3) (r.cos^6) := by
    unfold Read
    push_cast
    exact ⟨(chess_regular ho).xx_mean r i,(chess_regular ho).yy_mean r i,(chess_regular ho).zz_mean r i⟩
  rcases chess_ends ho i with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at he
  · exact he
  exact he.swap

end Trial
end FrustratedXXZ
