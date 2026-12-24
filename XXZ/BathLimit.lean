module

public import XXZ.BathRotate

/-!
# A pressure lower bound with the full sequence of side lengths
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X} {B : Frame}

theorem raw_upper (h : Even (L+3)) (B : Frame) (hu : B.u = 2*t) (hv : B.v = 2*t) (hw : B.w = K)
    (ψ : Wave (Site L)) (hm : mass ψ = 1) :
    raw B ψ ≤ 4*(boxPressure t K (2*K) L - K/2)*volume L := by
  obtain ⟨φ,he,hφ⟩ := gauge h B hu hv hw ψ
  rw [← hφ,bare_energy _ _ (he.trans hm)]
  obtain ⟨ξ,hξ⟩ := exists_ground t K (2*K) L
  rw [hξ.pressure]
  have hx := hξ.2 _ (he.trans hm)
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ (volume_pos L).ne']
  linarith only [hx]

theorem limit (B : Frame) (hv : B.v = 2*t) (hc : (B.u = 2*t ∧ B.w = K) ∨ (B.u = K ∧ B.w = 2*t))
    {z : ℝ} (trial : ∀ L, Even (L+3) → ∃ ψ : Wave (Node L), mass ψ = 1 ∧
       4*z*volume L ≤ value B true ψ) : K/2 + z ≤ pressure t K (2*K) := by
  have hl : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  apply ge_of_tendsto ((box_pressure_limit t K (2*K)).comp hl)
  refine Eventually.of_forall fun n => ?_
  let L := 2*n+1
  have h : Even (L+3) := by rw [even_iff_two_dvd]; unfold L; omega
  obtain ⟨ψ,hm,hψ⟩ := trial L h
  have he : ∀ ξ : Wave (Site L), mass ξ = 1 → raw B ξ ≤ 4*(boxPressure t K (2*K) L - K/2)*volume L := by
    intro ξ hm
    rcases hc with ⟨hu,hw⟩|⟨hu,hw⟩
    · exact raw_upper h B hu hv hw ξ hm
    obtain ⟨φ,hφ,hr⟩ := rotate B ξ
    rw [← hr]
    exact raw_upper h B.rot hw hv hu φ (hφ.trans hm)
  have hx := le_of_mul_le_mul_right (hψ.trans (readout h B _ he ψ hm)) (volume_pos L)
  change K/2 + z ≤ boxPressure t K (2*K) L
  linarith only [hx]

end XY.Square.Bath
