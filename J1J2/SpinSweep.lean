module

public import J1J2.SpinLevel
public import J1J2.Sweep

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace SpinHamiltonian

open TorusWindow
open scoped ComplexOrder

variable {L : ℕ} {g K : ℝ} {ψ : Wave (Site L)} {x y : Site L}

/-- The extent of the set of longitudinal bond energies is the jump
of the thermodynamic derivatives. The interval need not be sampled
by local limits of periodic ground states. -/
theorem width (g : ℝ) :
    IsGreatest {d : ℝ | ∃ u v : State, Ground (1/2) 1 g u ∧ Ground (1/2) 1 g v ∧
      d = zRate g u - zRate g v} (jump g) := by
  obtain ⟨u,v,hu,hv,hl,hr,ht⟩ := rate_range g
  change IsGreatest _ (leftRate g - rightRate g)
  refine ⟨⟨u,v,hu,hv,by rw [hl,hr]⟩,?_⟩
  rintro _ ⟨p,q,hp,hq,rfl⟩
  exact sub_le_sub (ht _ hp).2 (ht _ hq).1

theorem characterize (g : ℝ) :
    DifferentiableAt ℝ (energyDensity g) 1 ↔
      ∀ u, Ground (1/2) 1 g u → zRate g u = energyDensity g 1 / 3 := by
  obtain ⟨p,q,hp,hq,h,hl,hr⟩ := envelope g 1
  constructor
  · intro he
    have heq : zRate g p = zRate g q := by
      rw [← hl.derivWithin (uniqueDiffWithinAt_Iic _),
          ← hr.derivWithin (uniqueDiffWithinAt_Ici _),
          he.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _),
          he.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)]
    have hw (u) (hu : Ground (1/2) 1 g u) : zRate g u = zRate g p :=
      le_antisymm (h _ hu).2 (heq.trans_le (h _ hu).1)
    intro u hu
    have hs := sum_rate hu.1 g
    rw [hu.value,hw _ hu.swap_x,hw _ hu.swap_y,hw _ hu] at hs
    linarith only [hs,hw _ hu]
  intro hu
  rw [hu _ hp] at hl
  rw [hu _ hq] at hr
  have hd := hl.union hr
  rw [Set.Iic_union_Ici,hasDerivWithinAt_univ] at hd
  exact hd.differentiableAt

theorem density_slope (he : Even (L+3)) (hg : 0 ≤ g) (hu : g < 1/2) :
    HasDerivAt (fun K => floor L g K / volume L) (floor L g 1 / volume L / 3) 1 := by
  simp only [density he]
  exact FiniteSweep.finite_derivative he hg hu

theorem limiting_slope (hg : 0 ≤ g) (hu : g < 1/2) :
    Tendsto (fun n : ℕ => deriv (fun K => floor (2*n+1) g K / volume (2*n+1)) 1)
      atTop (𝓝 (energyDensity g 1 / 3)) := by
  refine (FiniteSweep.finite_limit hg hu).congr fun n => ?_
  simp only [density (show Even (2*n+1+3) from ⟨n+2,by omega⟩)]
  rfl

end SpinHamiltonian
end FrustratedXXZ
