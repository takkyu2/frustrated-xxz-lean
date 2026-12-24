module

public import XXZ.LawUnique

/-!
# Classification for every period by refinement to an even period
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

open Mixing

theorem mean_convex (L : ℕ) (ω η : State) (a b : ℝ) :
    cellMean L (a • ω + b • η) = a • cellMean L ω + b • cellMean L η := by
  funext v
  simp only [cellMean,Pi.add_apply,Pi.smul_apply,Complex.real_smul,mul_add,sum_add_distrib,mul_sum]
  congr 1
  · exact sum_congr rfl (fun _ _ => mul_left_comm ..)
  exact sum_congr rfl (fun _ _ => mul_left_comm ..)

theorem periodic_convex (t K μ : ℝ) (L : ℕ) :
    Convex ℝ {ω | PeriodicMin t K μ L ω} := by
  intro u hu v hv a b ha hb hab
  refine ⟨stationary_convex (stride L) hu.1 hv.1 ha hb hab,?_⟩
  rw [mean_convex]
  exact convex_min t K μ hu.2 hv.2 ha hb hab

theorem same_mean {R : ℕ} (h : Repeats L ω) (k : Repeats R ω) : cellMean L ω = cellMean R ω := by
  rw [← mean_of_ti (mean_ti h) R,← mean_of_ti (mean_ti k) L]
  funext v
  simp only [mean_word,atPos,block,Complex.real_smul,mul_sum,plane.comp]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [add_comm,mul_left_comm]

theorem subdivide (h : PeriodicMin t K μ L ω) : ∃ R, Even (R+3) ∧ PeriodicMin t K μ R ω := by
  let R := 2*L+3
  have he : R+3 = (L+3)+(L+3) := by unfold R; omega
  have hw : Repeats R ω := by
    refine ⟨h.1.1,?_⟩
    intro x v
    rw [he,add_smul,← smul_add]
    exact h.1.2 _ _
  exact ⟨R,⟨_,he⟩,hw,by rw [← same_mean h.1 hw]; exact h.2⟩

variable {F : Direction → State}

theorem laws (ht : 0 < t) (he : Top t η) (hc : Continuous F) (hr : Set.range F = spinOrbit η) :
    PeriodicMin t (2*t) (2*(2*t)) L ω ↔
    Repeats L ω ∧ ∃ p, neelMixture F p = ω := by
  let : CompactSpace Direction := compact_direction
  refine ⟨fun h => ⟨h.1,?_⟩,?_⟩
  · change ω ∈ Set.range (Mixing.blend F)
    obtain ⟨R,hR,hw⟩ := subdivide h
    by_contra hn
    obtain ⟨f,r,hf,hf'⟩ := geometric_hahn_banach_closed_point
      (Mixing.convex hc) (Mixing.compact hc).isClosed hn
    have hm (u v w : State) (h : Mid w u v) : f w = (f u + f v)/2 := by
      rw [← h.eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      ring
    obtain ⟨ξ,hξ,hl,hx⟩ := peak (compact_min _ _ _ R) hw f.continuous hm
    have hg : ξ ∈ Set.range F := by
      rw [hr,← orbit_eq ht hR he]
      exact ⟨hξ,hx⟩
    obtain ⟨z,rfl⟩ := hg
    exact (hf (F z) (Mixing.pure F z)).not_ge (hf'.le.trans hl)
  rintro ⟨hw,p,rfl⟩
  have hh (u) : Point t 1 (F u) := by
    rw [orbit_eq ht (by decide : Even (1+3)) he,← hr]
    exact Set.mem_range_self _
  have hu : PeriodicMin t (2*t) (2*(2*t)) 1 (neelMixture F p) :=
    blend_mem hc (compact_min _ _ _ 1) (periodic_convex ..) (fun u => (hh u).min) p
  exact ⟨hw,by rw [same_mean hw hu.1]; exact hu.2⟩

end Neel

end XY.Square
