module

public import XXZ.BondFeed

/-!
# Complex source terms compatible with the current perturbation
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

structure Beam (H Z : BulkOp) (Ω : Set ℂ) : Prop where
  hLocal : LocalSum H
  zLocal : LocalSum Z
  hSelf : star H = H
  zSelf : star Z = Z
  gen : ∀ L z, z ∈ Ω → ∀ r : ℝ, 0 ≤ r →
    Generates (changeBasis (r • (H L + z • Z L)))

theorem main_beam : Beam 0 spins right := by
  refine ⟨LocalSum.zero,spins_local,star_zero _,spins_self,?_⟩
  intro L z hz r hr
  rw [Pi.zero_apply,zero_add,← Complex.coe_smul,smul_smul,spins,smul_sum,basis_sum]
  apply Generates.sum
  intro i _
  apply Ray.W_gen
  change 0 < z.re at hz
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  positivity

theorem disk_beam (hv : 0 ≤ v) (hf : Port.Small f v) :
    Beam (v • spins) (Potential f) disc :=
  ⟨spins_local.real _,hf.loc hv,by rw [star_smul,star_trivial,spins_self],potential_self _,
    fun L _ hz _ hr => hf.gen hv hz L hr⟩

def input (t : ℝ) (H Z : BulkOp) : Signal := fun z => costOp t + H + z • Z

def payoff (t : ℝ) (H Z : BulkOp) (x : ℝ) := costOp t + H + x • Z

theorem Beam.mode (h : Beam H Z Ω) (t : ℝ) : ∃ B', Mode (input t H Z) B' := by
  have hh : Mode (fun _ => costOp t + H) (fun _ => 0) := by
    simpa using Mode.single ((cost_local t).add h.hLocal) (fun z => hasDerivAt_const z (1:ℂ))
  exact ⟨_,hh.add (Mode.single h.zLocal hasDerivAt_id')⟩

theorem Beam.varies (h : Beam H Z Ω) (t : ℝ) : Varies (payoff t H Z) :=
  (Varies.const ((cost_local t).add h.hLocal)).add ((Varies.const h.zLocal).scale continuous_id)

theorem Beam.sym (h : Beam H Z Ω) (t : ℝ) (z : ℂ) :
    Pulse.sym (input t H Z z) = payoff t H Z z.re := by
  rw [Pulse.sym,input,payoff,star_add,star_add,cost_self,h.hSelf,star_smul,h.zSelf,Complex.star_def,
    add_add_add_comm,← add_smul,Complex.add_conj]
  simp only [← Complex.coe_smul]
  push_cast
  module

theorem Beam.adj (h : Beam H Z Ω) (t x : ℝ) : star (input t H Z x) = input t H Z x := by
  rw [input,star_add,star_add,cost_self,h.hSelf,star_smul,h.zSelf,Complex.star_def,Complex.conj_ofReal]

end Iso

end XY.Square.Pulse
