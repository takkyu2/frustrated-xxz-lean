module

public import XXZ.SpinPole
public import XXZ.SphereModel

/-!
# Full orbit of periodic extreme states in occupation variables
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

theorem checkerGauge_eq (ω : State) : checkerGauge ω = gauge ω := by
  funext w
  have he (p : Cell × Bool) : (if p.2 then conj (signAt p.1) else signAt p.1) =
      (stagger p.1 : ℂ) := by split <;> simp [signAt]
  simp only [checkerGauge,gauge,rotate,wordPhase,he]

theorem y_eq (a b : ℝ) (ω : State) : yRotation a b ω = spin a b ω := by
  funext w
  induction w generalizing ω with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨x,i⟩ := p
    unfold yRotation at *
    simp only [List.foldr_cons,spin,ih]
    rfl

theorem mem_orbit :
    ω ∈ spinOrbit η ↔ ∃ (a b : ℝ) (z : ℂ), a^2+b^2=1 ∧ ‖z‖ = 1 ∧ ω = ray η a b z := by
  simp only [spinOrbit,Set.mem_ofPred_eq,checkerGauge_eq,y_eq,Mixing.rotation_eq]
  constructor
  · rintro ⟨a,b,z,hs,hω⟩
    exact ⟨a,b,z,hs,Circle.norm_coe _,hω⟩
  rintro ⟨a,b,z,hs,hz,hω⟩
  exact ⟨a,b,⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; simpa using hz⟩,hs,hω⟩

theorem orbit_eq (ht : 0 < t) (hl : Even (L+3)) (he : Top t η) :
    Point t L ω ↔ ω ∈ spinOrbit η := by
  rw [mem_orbit]
  constructor
  · intro hw
    obtain ⟨a,b,z,hs,hz,hf⟩ := pole ht hl he hw
    exact ⟨a,b,z,hs,hz,hf _ hw rfl rfl⟩
  rintro ⟨a,b,z,hs,hz,rfl⟩
  exact pure_phase hz (pure_turn hl hs (top_point ht he L))

end Neel

end XY.Square
