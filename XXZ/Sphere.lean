module

public import XXZ.CellMixture

/-!
# Néel-sphere structure at the antiferromagnetic isotropic point
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Neel

open CellOrder Finset Matrix

variable {L : ℕ} {t K μ a b c d : ℝ} {ω η ξ : State} {x y : Cell}
  {w v : Word Cell} {z : ℂ}

theorem at_even : PeriodicExtreme t K μ L ω ↔ Pure t K μ L ω :=
  ⟨fun h => ⟨h.1,fun u hu v hv => h.2 u v hu hv⟩,
    fun h => ⟨h.min,fun u v hu hv => h.2 u hu v hv⟩⟩

theorem main :
    ∀ t : ℝ, 0 < t →
    ∃ (η : State) (F : Direction → State), Minimizes t (2*t) (4*t) η ∧
      transverse η = M t (2*t) (4*t) ∧ Continuous F ∧ Set.range F = spinOrbit η ∧
      (∀ d, SpatialCluster (F d) ∧ ∀ x : Cell,
        F d [(x,false)] = ((M t (2*t) (4*t)/2 : ℝ) : ℂ) * d.val.1 ∧
        stagger x * ((corr (F d) x x).re - 1/2) = M t (2*t) (4*t)/2 * d.val.2) ∧
      (∀ L, Even (L+3) → ∀ ω, PeriodicExtreme t (2*t) (4*t) L ω ↔ ω ∈ Set.range F) ∧
      (∀ L ω, PeriodicMin t (2*t) (4*t) L ω ↔ Repeats L ω ∧ ∃ p, neelMixture F p = ω) ∧
      (0 < M t (2*t) (4*t) → Function.Injective (neelMixture F)) := by
  intro t ht
  rw [show 4*t = 2*(2*t) by ring]
  obtain ⟨η,he,hm,_⟩ := M_attained t (2*t) (2*(2*t))
  have hη : Top t η := ⟨he.1,hm⟩
  obtain ⟨F,hc,hr,hv⟩ := descent ht hη
  have ho (u) : F u ∈ spinOrbit η := hr ▸ Set.mem_range_self u
  have hp (u) : Point t 1 (F u) := (orbit_eq ht (by decide : Even (1+3)) hη).mpr (ho u)
  have hg (u) := cluster_orbit ht hη (ho u)
  refine ⟨η,F,he.1,hm,hc,hr,fun u => ⟨hg u,?_⟩,?_,fun _ _ => laws ht hη hc hr,?_⟩
  · intro x
    exact ⟨((hp u).constant_b ht (by positivity) x).trans (hv u).1,
      (vertical_constant ht (by decide) (hp u) x).trans (hv u).2⟩
  · intro L hl ω
    rw [hr,at_even]
    exact orbit_eq ht hl hη
  intro hm'
  have hpos : 0 < radius t := half_pos hm'
  have hi : Function.Injective F := by
    intro u v h
    have hb := (hv u).1.symm.trans ((congrArg amplitude h).trans (hv v).1)
    have hz := (hv u).2.symm.trans ((congrArg (fun ω => sz ω 0) h).trans (hv v).2)
    exact Subtype.ext (Prod.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') hb)
      (mul_left_cancel₀ hpos.ne' hz))
  let : CompactSpace Direction := compact_direction
  exact Family.injective (L := 1) ⟨hc,fun u => (hp u).min.1,hg⟩ hi

end Neel

end XY.Square
