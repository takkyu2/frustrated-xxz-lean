module

public import XXZ.AxialChoice

/-!
# Each periodic extreme state belongs to one orbit and is fixed by its Néel vector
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

def Top (t : ℝ) (ω : State) :=
  Minimizes t (2*t) (2*(2*t)) ω ∧ transverse ω = M t (2*t) (2*(2*t))

def ray (η : State) (a b : ℝ) (z : ℂ) := phase z (meridian a b η)

def Axis (ω : State) := sy ω 0 = 0 ∧ sz ω 0 = 0 ∧ 0 ≤ sx ω 0

theorem zero_axis (ht : 0 < t) (hl : Even (L+3)) (he : Top t η)
    (hw : Point t L ω) (ha : Axis ω) : ω = η := by
  apply hw.on_axis ht (by positivity) le_rfl hl he.1 he.2 _ ha.1 ha.2.2
  intro x
  have hh := (vertical_constant ht hl hw x).trans ha.2.1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by
    intro hx
    simpa [hx] using stagger_unit x))

theorem pole (ht : 0 < t) (hl : Even (L+3)) (he : Top t η)
    (_hw : Point t L ω) :
    ∃ (a b : ℝ) (z : ℂ), a^2+b^2=1 ∧ ‖z‖ = 1 ∧
      ∀ ξ, Point t L ξ → amplitude ξ = amplitude ω → sz ξ 0 = sz ω 0 → ξ = ray η a b z := by
  obtain ⟨z,hz,hy⟩ := fix_azimuth ω
  obtain ⟨a,b,hs,hz',hx⟩ := polar (sx (phase z ω) 0) (sz (phase z ω) 0)
  refine ⟨a,-b,conj z,by simpa using hs,by simpa using hz,?_⟩
  intro ξ hξ hh hv
  have hp := pure_phase hz hξ
  have hb : amplitude (phase z ξ) = amplitude (phase z ω) := by
    rw [phase_amplitude,phase_amplitude,hh]
  have hx' : sx (phase z ξ) 0 = sx (phase z ω) 0 := congrArg Complex.re hb
  have hy' : sy (phase z ξ) 0 = 0 := (congrArg Complex.im hb).trans hy
  have hv' : sz (phase z ξ) 0 = sz (phase z ω) 0 := by rw [phase_z hz,phase_z hz,hv]
  have ha : Axis (meridian a b (phase z ξ)) := by
    rw [Axis,meridian_y hs hp.min.1.1,meridian_z hs hp.min.1.1,meridian_x hp.min.1.1,hx',hv']
    exact ⟨hy',hz',hx⟩
  have hf := zero_axis ht hl he (pure_turn hl hs hp) ha
  rw [ray,← hf,meridian_inverse hs hp.min.1.1]
  exact (rotate_inv (fun _ => z) (fun _ => hz) ξ).symm

theorem unique_vector (ht : 0 < t) (hl : Even (L+3)) (he : Top t η)
    (hw : Point t L ω) (hv : Point t L ξ) (hh : amplitude ξ = amplitude ω)
    (hz : sz ξ 0 = sz ω 0) : ξ = ω := by
  obtain ⟨_,_,_,_,_,hf⟩ := pole ht hl he hw
  exact (hf _ hv hh hz).trans (hf _ hw rfl rfl).symm

theorem top_point (ht : 0 < t) (he : Top t η) (L : ℕ) : Point t L η := by
  let f (ω : State) := transverse (cellMean L ω)
  have hc : Continuous f := continuous_transverse.comp (continuous_mean L)
  have hm (u v w) (h : Mid w u v) : f w = (f u + f v)/2 :=
    transverse_mid _ _ _ (mean_mid L h)
  obtain ⟨ω,hw,hl,hx⟩ := peak (compact_min t (2*t) (2*(2*t)) L)
    (periodic_of_min he.1 L) hc hm
  have hp : Point t L ω := ⟨hw,hx⟩
  have h : transverse (cellMean L ω) = M t (2*t) (2*(2*t)) := by
    unfold f at hl
    rw [mean_of_ti he.1.1,he.2] at hl
    exact le_antisymm hw.2.le_M hl
  have hk : |2*t| ≤ 2*t := (abs_of_pos (by positivity)).le
  have hu : cellMean L ω = η := Upper.maximizer_unique ht hk
    (show cellMean L ω ∈ Upper.top t (2*t) (2*(2*t)) from ⟨hw.2,h⟩) he
  rw [← hu,hp.identify (Pulse.Iso.top_clusters ht hk hw.2 h)]
  exact hp

end Neel

end XY.Square
