module

public import XXZ.BoardField
public import XXZ.SineNote

/-!
# Stable products for the staggered source and arbitrary diagonal modulations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}


def beacon (b : ℝ) : Signal := fun z => base 0 b (2*b) + z • board

def signal (b : ℝ) (x : ℝ) := base 0 b (2*b) + x • board

theorem beacon_mode (b : ℝ) : ∃ B, Mode (beacon b) B := by
  have hh : Mode (fun _ => base 0 b (2*b)) (fun _ => 0) := by
    simpa using Mode.single (base_local 0 b (2*b)) (fun t => hasDerivAt_const t (1:ℂ))
  exact ⟨_,hh.add (Mode.single board_local hasDerivAt_id')⟩

theorem beacon_sym (b : ℝ) (z : ℂ) : sym (beacon b z) = signal b z.re := by
  rw [sym,beacon,signal,star_add,base_self,star_smul,board_self,Complex.star_def,
    add_add_add_comm,← add_smul,Complex.add_conj]
  simp only [← Complex.coe_smul]
  push_cast
  module

theorem signal_varies (b : ℝ) : Varies (signal b) :=
  (Varies.const (base_local _ _ _)).add ((Varies.const board_local).scale continuous_id)

theorem beacon_gen (ht : 0 ≤ t) (hk : 2*t < K) (b : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ L, Even (L+3) → ∀ {U : Op (Site L)}, Bridge U →
    ∀ z ∈ Ray.right, ∀ r : ℝ, 0 ≤ r → Generates (changeBasis
      (act U (r • (base t K (2*K) L + s^2 • beacon b z L)))) := by
  have hh : Continuous (fun s : ℝ => K+s^2*b) := by fun_prop
  filter_upwards [(hh.continuousAt (x := 0) |>.mono_left nhdsWithin_le_nhds).eventually
    (lt_mem_nhds (by simpa : 2*t < K+0^2*b))] with s hs L hl U h z hz r hr
  have he : base t K (2*K) + s^2 • base 0 b (2*b) =
      base t (K+s^2*b) (2*(K+s^2*b)) := by
    rw [base_add,mul_zero,add_zero,show 2*K+s^2*(2*b) = 2*(K+s^2*b) from by ring]
  rw [beacon,Pi.add_apply,Pi.smul_apply,smul_add (s^2),← add_assoc,
    show base t K (2*K) L + s^2 • base 0 b (2*b) L = _ from congrFun he L,
    smul_add,act_add,basis_add]
  apply Generates.add (h.stable hl ht hs.le hr)
  rw [← Complex.coe_smul,← Complex.coe_smul (s^2),smul_smul,smul_smul]
  apply h.field
  change 0 < z.re at hz
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,sub_zero]
  positivity

open scoped Matrix.Norms.Operator in
theorem gate_exp (h : IsGate U) (A : Op (Site L)) : act U (exp A) = exp (act U A) := by
  let g : Op (Site L) →+* Op (Site L) :=
    { toFun := act U
      map_one' := h.one
      map_zero' := by simp [act]
      map_add' := act_add _
      map_mul' := h.act_mul }
  have hc : Continuous g := by
    change Continuous (act U)
    unfold act
    fun_prop
  exact map_exp g hc A

variable {ι : Type} [Fintype ι] {T : ι → Tone} {P : ℝ}

theorem runs (ht : 0 ≤ t) (hk : 2*t < K) (b : ℝ) (hh : Chord (base t K (2*K)) T P)
    (hp : ∀ i, Permitted (T i).X ∧ Permitted (T i).Y) :
    Runs (base t K (2*K)) (force T) (beacon b) P := by
  obtain ⟨B',hb⟩ := beacon_mode b
  have hf (u : ℝ) : Permitted (force T u) := by
    apply Permitted.sum
    intro i _
    rw [Tone.drive_eq]
    exact ((hp i).1.real _).add ((hp i).2.real _)
  filter_upwards [beacon_gen ht hk b] with s hs L hl
  obtain ⟨U,h⟩ := bridge hl
  let V : unitary (Op (Site L)) := ⟨U,⟨h.gate,h.gate.rev⟩⟩
  refine ⟨fun u => (differentiable_const _ |>.add
    ((hb.diff L).const_smul (s^2))),⟨star V,?_⟩,?_⟩
  · intro z hz u r hr
    simp only [Unitary.coe_star,star_star]
    change Upper.Good (act U (exp _))
    rw [gate_exp h.gate]
    refine ⟨?_,Matrix.isUnit_exp _⟩
    rw [basis_exp,add_right_comm,smul_add,act_add,basis_add,smul_smul]
    exact ((hs L hl h z hz r hr).add (hf u L h (r*s))).exp
  intro x u
  have hg : (base t K (2*K) L)ᴴ = base t K (2*K) L := congrFun (base_self ..) L
  have he : (beacon b x L)ᴴ = beacon b x L := by
    have ha : star (beacon b x) = beacon b x := by
      rw [beacon,star_add,base_self,star_smul,board_self,Complex.star_def,Complex.conj_ofReal]
    exact congrFun ha L
  have hw : (force T u L)ᴴ = force T ((P-u:ℝ):ℂ) L := congrFun (hh.reflect u) L
  simp only [conjTranspose_add,conjTranspose_smul,star_trivial,hg,he,hw]

end Axis

end XY.Square.Pulse
