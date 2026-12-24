module

public import XXZ.Fields
public import XY.Band

/-!
# Exact restriction to the pure hard-core XY model
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

variable {t μ : ℝ} {ω : State}

theorem zero_H (t μ : ℝ) (L : ℕ) : hamiltonian t 0 μ L = XY.hamiltonian t μ L := by
  simp [hamiltonian_add]

theorem zero_energy (t μ : ℝ) (L : ℕ) : energy t 0 μ L = XY.energy t μ L := by
  funext ψ
  simp [energy_add]

theorem zero_ground (t μ : ℝ) : Ground t 0 μ = XY.Ground t μ := by
  funext L ψ
  simp only [Ground,XY.Ground,zero_energy]

theorem zero_min (t μ : ℝ) : Minimizes t 0 μ = XY.Minimizes t μ := by
  funext ω
  simp [Minimizes,XY.Minimizes,densityEnergy_add]

theorem zero_extreme (t μ : ℝ) : Extremal t 0 μ = XY.Extremal t μ := by
  funext ω
  simp only [Extremal,XY.Extremal,zero_min]

theorem zero_pressure (t : ℝ) : pressure t 0 = XY.pressure t := by
  funext μ
  simp [pressure,XY.pressure,densityEnergy_add]

theorem zero_filling (t : ℝ) : filling t 0 = XY.filling t := by
  funext μ
  rw [filling,zero_pressure,XY.filling]

theorem zero_gibbs (t μ : ℝ) : gibbs t 0 μ = XY.gibbs t μ := by
  funext β L w
  simp only [gibbs,XY.gibbs,zero_H]

theorem zero_kubo (t μ : ℝ) : kubo t 0 μ = XY.kubo t μ := by
  funext a ν L ψ
  simp only [kubo,XY.kubo,zero_H,zero_energy]

theorem zero_optical (t μ : ℝ) : Optical t 0 μ = XY.Optical t μ := by
  funext a D
  simp only [Optical,XY.Optical,zero_ground,zero_kubo]

theorem zero_drude (t μ : ℝ) : drude t 0 μ = XY.drude t μ := by
  funext a
  simp only [drude,XY.drude,zero_optical]

theorem zero_agree (ht : 0 < t) (hμ : μ ∈ XY.band t) : Agree t 0 μ := by
  rw [Agree,zero_min]
  exact neutral_agreement ht hμ

theorem zero_condensed (ht : 0 < t) (hμ : μ ∈ XY.band t)
    (h : Minimizes t 0 μ ω) :
    Tendsto (corr ω 0) cofinite (𝓝 (((M t 0 μ)^2 / 4 : ℝ) : ℂ)) ∧
    condensate ω = (M t 0 μ)^2 / 4 ∧
    0 < minority ω / 5000 ∧ minority ω / 5000 < condensate ω ∧
    ∀ F : Finset Cell, F.Nonempty → condensate ω ≤ window ω F := by
  have hm := (zero_agree ht hμ).M_sq h
  rw [zero_min] at h
  obtain ⟨hl,hb⟩ := XY.bec_bulk t μ ht hμ ω h
  exact ⟨by rwa [← hm],hm,hb⟩

theorem zero_order (ht : 0 < t) (hμ : μ ∈ XY.band t) : 0 < M t 0 μ := by
  obtain ⟨ω,h⟩ := ti_exists t 0 μ
  obtain ⟨_,he,hp,hq,_⟩ := zero_condensed ht hμ h
  exact lt_of_le_of_ne (M_nonneg _ _ _) fun hn => by
    rw [← hn] at he
    linarith

theorem zero_optics (ht : 0 < t) (hμ : μ ∈ XY.band t) (h : Minimizes t 0 μ ω) :
    (∀ a, corr ω 0 (step a) = (G ω : ℂ)) ∧
    drude t 0 μ false = drude t 0 μ true ∧ 0 < G ω ∧ G ω ≤ minority ω ∧
    ∀ a, (∀ D, Optical t 0 μ a D ↔ D = drude t 0 μ a) ∧
      0 < 2 * t * minority ω / 5000 ^ 2 ∧
      2 * t * minority ω / 5000 ^ 2 < 2 * t * condensate ω ^ 2 / G ω ∧
      2 * t * condensate ω ^ 2 / G ω ≤ drude t 0 μ a ∧ drude t 0 μ a ≤ 2 * t * G ω := by
  rw [zero_min] at h
  rw [zero_optical,zero_drude]
  exact XY.optical_drude t μ ht hμ ω h

theorem zero_equation (ht : 0 < t) :
    ContDiff ℝ 1 (pressure t 0) ∧
    (∀ μ ω, Minimizes t 0 μ ω → HasDerivAt (pressure t 0) (rho ω) μ) ∧
    Continuous (filling t 0) ∧ StrictMonoOn (filling t 0) (XY.band t) ∧
    Set.BijOn (filling t 0) (XY.band t) (Set.Ioo 0 1) := by
  simp only [zero_pressure,zero_min,zero_filling]
  exact XY.equation_of_state t ht

end XY.Square
