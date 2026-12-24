module

public import J1J2.SurfaceTriplet

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace Surface

variable {L : ℕ} {t K g : ℝ} {ω : State} {ψ : Wave (Site L)}

/-- Positive increments resolving the two slopes and simultaneous
ground-vector choices exist for every sequence of couplings. -/
theorem witness (G : ℕ → ℝ) :
    ∃ (N : ℕ → ℕ) (D : ℕ → ℝ) (φ ξ ζ : ∀ n, Wave (Site (N n))),
      Tendsto N atTop atTop ∧ Tendsto D atTop (𝓝 0) ∧
      Tendsto (fun n => ((N n:ℝ)+3)*D n) atTop atTop ∧
      ∀ n, Even (N n+3) ∧ 0 < D n ∧ D n ≤ 1 ∧
        TorusGround (1/2) (1-D n) (G n) (φ n) ∧ TorusGround (1/2) 1 (G n) (ξ n) ∧
        TorusGround (1/2) (1+D n) (G n) (ζ n) := by
  let N (n : ℕ) := 2*(n+1)^2+1
  let D (n : ℕ) := 1/((n:ℝ)+1)
  have he (n : ℕ) : Even (N n+3) := ⟨(n+1)^2+2,by unfold N; ring⟩
  have hn : Tendsto N atTop atTop := by
    refine tendsto_atTop_mono (f:=id) (fun n => ?_) tendsto_id
    unfold N
    simp only [id]
    nlinarith
  have hd : Tendsto D atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hs : Tendsto (fun n => ((N n:ℝ)+3)*D n) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R:=ℝ))
    unfold N D
    push_cast
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith
  choose φ hp using fun n => FiniteSweep.exists_ground (he n) (G n) (1-D n)
  choose ξ hq using fun n => FiniteSweep.exists_ground (he n) (G n) 1
  choose ζ hr using fun n => FiniteSweep.exists_ground (he n) (G n) (1+D n)
  refine ⟨N,D,φ,ξ,ζ,hn,hd,hs,fun n => ⟨he n,?_,?_,hp n,hq n,hr n⟩⟩
  · unfold D; positivity
  unfold D
  rw [div_le_iff₀ (by positivity)]
  simp

end Surface
end FrustratedXXZ
