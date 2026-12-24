module

public import J1J2.DoubleCover

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Trial.Double

open XY XY.Square XY.Square.RotorBox Matrix Finset

variable {n : ℕ} {ι X : Type} [Fintype X] {e : Fin n ↪ X}
  {A B C : Op X} {u v : Bool}

variable [Fintype ι] {l k : List (Wire n)} {g f : Bipart ι X} {i : ι} {a : Wire n}
  {p q : Ratio} {r s : Rotor} {x y : Fin n}

/-- Only gates meeting the two sites of a test, followed by gates
meeting any endpoint of those, can affect its expectation. -/
structure Cone (l k : List (Wire n)) (x y : Fin n) : Prop where
  front : l.Nodup
  back : k.Nodup
  fx : (touch l x).length = 4
  fy : (touch l y).length = 4
  bx : (touch k x).length = 4
  by' : (touch k y).length = 4
  total : ∀ a ∈ l, (touch k a.1).length = 4 ∧ (touch k a.2).length = 4

structure Layout (e : Fin n ↪ X) (g f : Bipart ι X) (l k : List (Wire n)) (x y : Fin n) : Prop
    extends Cone l k x y where
  first : Live e g l
  second : Live e f k
  regular : Four g
  regular' : Four f

omit [Fintype X] in
theorem Layout.next (h : Layout e g f l k x y) (ha : i ∈ ports e g l)
    {j : ι} (hj : j ∉ ports e f k) :
    (f.src j ≠ g.src i ∧ f.dst j ≠ g.src i) ∧
    (f.src j ≠ g.dst i ∧ f.dst j ≠ g.dst i) := by
  obtain ⟨b,hb,hm⟩ := mem_ports.mp ha
  rw [hm.1,hm.2]
  exact ⟨saturated h.second h.back h.regular' (h.total b hb).1 j hj,
    saturated h.second h.back h.regular' (h.total b hb).2 j hj⟩

theorem Layout.layer (h : Layout e g f l k x y) (r : Rotor)
    (hi : i ∉ ports e f k) : Commute (g.circuit.run r (ports e g l)) (f.circuit.P i) := by
  apply Commute.symm
  refine g.circuit.run_commute r _ fun j hj => ?_
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h.next hj hi
  exact ((independent h1 h2).2.1.mul_left (independent h3 h4).1).symm

omit [Fintype ι] in
theorem dual {U V : Op X} (h : Commute U V) (hv : Vᴴ = -V) : Commute Uᴴ V := by
  have hc := congrArg Matrix.conjTranspose h.eq
  rw [conjTranspose_mul,conjTranspose_mul,hv,neg_mul,mul_neg,neg_inj] at hc
  exact hc.symm

def state (g f : Bipart ι X) (r s : Rotor) :=
  g.circuit.run r univ *ᵥ (f.circuit.state s univ)

theorem state_unit (g f : Bipart ι X) (r s : Rotor) : mass (state g f r s) = 1 :=
  (act_norm (g.circuit.run_unit r _) _).trans (f.circuit.state_unit ..)

def LocalTest (A : Op X) (v z : X) : Prop :=
  ∀ {i j : X}, i ≠ v → j ≠ v → i ≠ z → j ≠ z → Commute A (skewY i * pauliX j)

theorem Layout.restrict (h : Layout e g f l k x y) (r s : Rotor)
    (ha : LocalTest A (e x) (e y)) :
    ev (state g f r s) A =
      ev (g.circuit.run r (ports e g l) *ᵥ f.circuit.state s (ports e f k)) A := by
  have hc (i) (_ : i ∈ univ) (hi : i ∉ ports e g l) : Commute A (g.circuit.P i) := by
    obtain ⟨h1,h2⟩ := saturated h.first h.front h.regular h.fx i hi
    obtain ⟨h3,h4⟩ := saturated h.first h.front h.regular h.fy i hi
    exact ha h1 h2 h3 h4
  unfold state
  rw [ev_post,ev_post,← act,← act,g.circuit.run_restrict r (subset_univ _) hc]
  apply f.circuit.weight_restrict s (subset_univ _)
  intro i _ hi
  obtain ⟨h1,h2⟩ := saturated h.second h.back h.regular' h.bx i hi
  obtain ⟨h3,h4⟩ := saturated h.second h.back h.regular' h.by' i hi
  have ht : Commute A (f.circuit.P i) := ha h1 h2 h3 h4
  have hz := h.layer r hi
  exact ((dual hz (f.circuit.skew i)).mul_left ht).mul_left hz

end FrustratedXXZ.Trial.Double
