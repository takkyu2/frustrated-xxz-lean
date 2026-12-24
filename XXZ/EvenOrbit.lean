module

public import XXZ.RotorForm

/-!
# Even quadratic data along the orbit and the extremal support bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

open Spectral
variable {z : ℂ} {D E : Spot}

variable {f : Curve}

def Circular (η : State) (V : State → ℝ) :=
  ∀ z : ℂ, ‖z‖ = 1 → V (phase z η) = z.re^2*V η + z.im^2*V (turnY η)

theorem Spin.bank (hs : Spin A B) (ha : Probe d A) (hw : AlignedState t K μ η)
    (hf : Bank f) : Circular η (readBank t K μ A f) := by
  intro z hz
  have hh := hs.full_turn hw hz
  rw [← hs.quarter hw] at hh
  exact same_form (ha.realizes (hw.minimum.phase hz))
    ((scale_form (ha.realizes hw.minimum) (sq_nonneg z.re)).add
     (scale_form (ha.realizes (turn_min hw.minimum)) (sq_nonneg z.im))) hh hf

theorem Spin.mass (hs : Spin A B) (hw : AlignedState t K μ η) :
    Circular η (fun ω => size t K μ ω A) := by
  intro z hz
  have hh := hs.full_turn hw hz
  rw [← hs.quarter hw] at hh
  simp only [size_full]
  exact DFunLike.congr_fun hh 1

theorem norm_eq (hz : ‖z‖ = 1) : z.re^2 + z.im^2 = 1 := by
  have he := Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at he
  nlinarith only [he]

namespace Circular

theorem scale (h : Circular η V) (c : ℝ) : Circular η (fun ω => c * V ω) := by
  intro z hz
  simp only [h z hz]
  ring

theorem add (h : Circular η V) (k : Circular η U) : Circular η (fun ω => V ω + U ω) := by
  intro z hz
  simp only [h z hz,k z hz]
  ring

theorem sub (h : Circular η V) (k : Circular η U) : Circular η (fun ω => V ω - U ω) := by
  intro z hz
  simp only [h z hz,k z hz]
  ring

theorem constant (c : ℝ) : Circular η (fun _ => c) := by
  intro z hz
  rw [← add_mul,norm_eq hz,one_mul]

theorem control (h : Circular η V) (hr : Region t K μ) (hw : Minimizes t K μ η)
    (hm : transverse η = M t K μ) : Controlled η V := by
  refine ⟨2 * |V η - V (turnY η)| / M t K μ,fun z hz => ?_⟩
  have hv := Upper.max_value (show η ∈ Upper.top t K μ from ⟨hw,hm⟩)
  have he : ordinate (phase z η) = -z.im*M t K μ := by
    rw [ordinate_eq (hw.phase hz).1.1,phase_amplitude,hv,Complex.mul_im,
      Complex.ofReal_im,Complex.ofReal_re]
    ring
  have hx : M t K μ ≠ 0 := hr.ordered.ne'
  rw [h _ hz,turn_ord hw,hm,he,show M t K μ - -z.im*M t K μ =
    (1+z.im)*M t K μ by ring,← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ hx]
  have hu : z.re^2 ≤ 2*(1+z.im) := by nlinarith only [norm_eq hz,sq_nonneg (1+z.im)]
  rw [show z.im^2 = 1-z.re^2 by linarith only [norm_eq hz]]
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self (V η - V (turnY η))) (sq_nonneg z.re),
    mul_le_mul_of_nonneg_right hu (abs_nonneg (V η - V (turnY η)))]

end Circular

theorem Spin.compare (hs : Spin A B) (ha : Drive true A) (hr : Region t K μ)
    (hw : Minimizes t K μ ω) (hη : Minimizes t K μ η) (hm : transverse η = M t K μ)
    (hf : Bank f) : readBank t K μ A f ω ≤ readBank t K μ A f (turnY η) := by
  have hp : Score t K μ (readBank t K μ A f) := by
    exact (ha.bank t K μ hf).equal (fun _ _ => by simp [energyScore,readBank])
  apply (from_score hr hp (bank_mid (of_drive ha) hf _ _ _)).compare hr hη hm _ hw
  exact (hs.bank (of_drive ha) (top_aligned hr hη hm) hf).control hr hη hm

theorem Spin.compare_live (hs : Spin A B) (ha : Drive true A) (hr : Region t K μ)
    (hw : Minimizes t K μ ω) (hη : Minimizes t K μ η) (hm : transverse η = M t K μ) :
    live t K μ A ω ≤ live t K μ A (turnY η) :=
  le_of_tendsto_of_tendsto (read_limit ha.patch hw) (read_limit ha.patch (turn_min hη))
    (Eventually.of_forall fun _ => hs.compare ha hr hw hη hm (high_bank _))


end Iso

end XY.Square.Pulse
