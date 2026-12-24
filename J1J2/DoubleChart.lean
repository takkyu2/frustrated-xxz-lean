module

public import J1J2.DoubleQuote

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Trial.Double

open XY XY.Square XY.Square.RotorBox Matrix Finset

variable {L : ℕ} {b c : Bool}

def delta (b c : Bool) (i : Fin 36) : Cell :=
  let r : ℤ := (i.val / 6 : ℕ)-2
  let s : ℤ := (i.val % 6 : ℕ)-2
  if b then (s,r) else (r,if c then -s else s)

theorem delta_inj (b c : Bool) : Function.Injective (delta b c) := by
  intro i j h
  apply Fin.ext
  cases b <;> cases c <;> simp [delta] at h <;> omega

def Fits (L : ℕ) := ∀ b c, Function.Injective (project L ∘ delta b c)

theorem fits : ∀ᶠ L in atTop, Fits L := by
  exact eventually_all.mpr fun b => eventually_all.mpr fun c =>
    project_eventually_injective ⟨delta b c,delta_inj b c⟩

def chart (h : Fits L) (x : Site L) (b c : Bool) : Fin 36 ↪ Site L :=
  ⟨fun i => x + project L (delta b c i),fun _ _ he => h b c (add_left_cancel he)⟩

theorem at_zero (h : Fits L) (x : Site L) (b c : Bool) :
    chart h x b c 14 = x := by
  change x + project L (delta b c 14) = x
  rw [show delta b c 14 = 0 by revert b c; decide +kernel]
  simp [project]

theorem at_step (h : Fits L) (x : Site L) (b : Bool) :
    chart h x b false 20 = x + project L (step b) := by
  change x + project L (delta b false 20) = _
  rw [show delta b false 20 = step b by revert b; decide +kernel]

theorem at_diag (h : Fits L) (x : Site L) (c : Bool) :
    chart h x false c 21 = x + project L (diagStep c) := by
  change x + project L (delta false c 21) = _
  rw [show delta false c 21 = diagStep c by revert c; decide +kernel]

def parityAt (u : Cell) : ZMod 2 := (u.1:ZMod 2) + u.2

theorem color_chart (ho : 2 ∣ L+3) (h : Fits L) (x : Site L) (i : Fin 36) :
    shade ho (chart h x b c i) = shade ho x + parityAt (delta b c i) := by
  change shade ho (x + project L (delta b c i)) = _
  simp only [shade,project,Prod.fst_add,Prod.snd_add,map_add,map_intCast,parityAt]
  abel

def Pattern (z : ZMod 2) (b c : Bool) (l : List (Wire 36)) : Prop :=
  ∀ a ∈ l, parityAt (delta b c a.1) = z ∧
    ∃ d u, delta b c a.2 = delta b c a.1 + move d u

variable {l : List (Wire 36)} {z : ZMod 2} {a : Wire 36}

theorem reach_chart (h : Fits L) (x : Site L)
    (ha : ∃ d u, delta b c a.2 = delta b c a.1 + move d u) :
    Reach (chart h x b c a.1) (chart h x b c a.2) := by
  obtain ⟨d,u,hu⟩ := ha
  refine ⟨d,u,?_⟩
  change x + project L (delta b c a.2) = x + project L (delta b c a.1) + _
  rw [hu,project_add,add_assoc]

theorem front_live (ho : 2 ∣ L+3) (h : Fits L) (x : Site L)
    (hz : shade ho x + z ≠ 0) (hl : Pattern z b c l) :
    Live (chart h x b c) (reverse (chess ho)) l := by
  intro a ha
  obtain ⟨ht,hu⟩ := hl a ha
  refine (link_reverse ho ?_).mpr (reach_chart h x hu)
  rwa [color_chart,ht]

theorem back_live (ho : 2 ∣ L+3) (h : Fits L) (x : Site L)
    (hz : shade ho x + z = 0) (hl : Pattern z b c l) :
    Live (chart h x b c) (chess ho) l := by
  intro a ha
  obtain ⟨ht,hu⟩ := hl a ha
  refine (link_chess ho ?_).mpr (reach_chart h x hu)
  rwa [color_chart,ht]

end FrustratedXXZ.Trial.Double
