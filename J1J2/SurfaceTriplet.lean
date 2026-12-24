module

public import J1J2.SurfaceView

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace Surface

variable {L : ℕ} {t K g : ℝ} {ω : State} {ψ : Wave (Site L)}

open TorusWindow

variable {N : ℕ → ℕ} {G D Y : ℕ → ℝ} {φ : ∀ n, Wave (Site (N n))} {a : Bool}

/-- The same sequences of volumes and frustrating couplings give three
distinct limiting patterns whenever the isotropic Bragg sum is positive. -/
theorem triplet {ξ ζ : ∀ n, Wave (Site (N n))}
    (hn : Tendsto N atTop atTop) (hd : Tendsto D atTop (𝓝 0)) (hg : Tendsto G atTop (𝓝 0))
    (hs : Tendsto (fun n => ((N n:ℝ)+3)*D n) atTop atTop)
    (h : ∀ n, Even (N n+3) ∧ 0 < D n ∧ D n ≤ 1 ∧ 0 ≤ G n ∧ G n < 1/2 ∧
      TorusGround (1/2) (1-D n) (G n) (φ n) ∧ TorusGround (1/2) 1 (G n) (ξ n) ∧
      TorusGround (1/2) (1+D n) (G n) (ζ n)) :
    Tendsto (fun n => signal (φ n)) atTop (𝓝 (radiusSq/2,radiusSq/2,0)) ∧
    Tendsto (fun n => signal (ξ n)) atTop (𝓝 (radiusSq/3,radiusSq/3,radiusSq/3)) ∧
    Tendsto (fun n => signal (ζ n)) atTop (𝓝 (0,0,radiusSq)) := by
  have l : Boxes N φ (fun _ => 1/2) (fun n => shift false (D n)) G :=
    ⟨hn,fun n => (h n).1,fun _ => by norm_num,fun n => sub_nonneg.mpr (h n).2.2.1,
      fun n => (h n).2.2.2.1,fun n => (h n).2.2.2.2.1,fun n => (h n).2.2.2.2.2.1⟩
  have m : Boxes N ξ (fun _ => 1/2) (fun _ => 1) G :=
    ⟨hn,fun n => (h n).1,fun _ => by norm_num,fun _ => zero_le_one,
      l.diag,l.upper,fun n => (h n).2.2.2.2.2.2.1⟩
  have r : Boxes N ζ (fun _ => 1/2) (fun n => shift true (D n)) G :=
    ⟨hn,fun n => (h n).1,fun _ => by norm_num,fun n => add_nonneg zero_le_one (h n).2.1.le,
      l.diag,l.upper,fun n => (h n).2.2.2.2.2.2.2⟩
  exact ⟨outer l hd hg hs (fun n => (h n).2.1), center m hg,
    outer r hd hg hs (fun n => (h n).2.1)⟩

theorem weight_nonneg : 0 ≤ radiusSq := by
  obtain ⟨w,h⟩ := physical_exists (1/2) 1 0
  rw [← isotropic_sum h]
  exact add_nonneg (add_nonneg (bX_pos h.1) (bY_pos h.1)) (bZ_pos h.1)

end Surface
end FrustratedXXZ
