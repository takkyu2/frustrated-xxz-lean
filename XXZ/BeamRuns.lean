module

public import XXZ.Beam

/-!
# Stable periodic products for bounded bond drives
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

open Disk Ray
variable {H Z : BulkOp} {Ω : Set ℂ} {e : Bool} {f : Mask}
  {ι : Type} [Fintype ι] {T : ι → Tone} {P δ ε : ℝ}

def Masked (A : Spot) (T : ι → Tone) := ∀ u : ℝ, ∃ f : Mask,
    SmallMask f ∧ force T u = spread f A

theorem Beam.runs (h : Beam H Z Ω) (ht : 0 ≤ t) (hh : Chord (base t (2*t) μ) T P)
    (hm : Masked (feed t e b c) T) :
    Runs (base t (2*t) μ) (force T) (input t H Z) P Ω := by
  obtain ⟨B',hb⟩ := h.mode t
  have hl : ∀ᶠ s : ℝ in 𝓝[>] 0, |2*s| < 1 := by
    have hc : Continuous (fun s : ℝ => |2*s|) := by fun_prop
    exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simp))
  filter_upwards [hl] with s hs L _
  refine Schedule.direct (fun u => (differentiable_const _ |>.add
    ((hb.diff L).const_smul (s^2)))) ?_ ?_
  · intro z hz u r hr
    obtain ⟨f,hf,he⟩ := hm u
    refine ⟨?_,Matrix.isUnit_exp _⟩
    have hx : s^2 • input t H Z z L = s^2 • costOp t L + s^2 • (H L + z • Z L) := by
      change s^2 • (costOp t L + H L + z • Z L) = _
      rw [add_assoc,smul_add]
    rw [basis_exp,he,hx,← add_assoc,smul_add r,basis_add,smul_smul r (s^2)]
    exact ((feed_gen ht hr hs hf μ e b c L).add (h.gen L z hz _ (mul_nonneg hr (sq_nonneg s)))).exp
  intro x u
  have hg : (base t (2*t) μ L)ᴴ = base t (2*t) μ L := congrFun (base_self ..) L
  have he : (input t H Z x L)ᴴ = input t H Z x L := congrFun (h.adj t x) L
  have hw : (force T u L)ᴴ = force T ((P-u:ℝ):ℂ) L := congrFun (hh.reflect u) L
  simp only [conjTranspose_add,conjTranspose_smul,star_trivial,hg,he,hw]

end Iso

end XY.Square.Pulse
