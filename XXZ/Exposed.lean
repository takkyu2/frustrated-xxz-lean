module

public import XXZ.ProfileTrial

/-!
# The stationary density gradient vanishes in every polarized extreme maximizer
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

open Ray

namespace Port

open Disk Upper Expansion

variable {t K μ a b c v : ℝ} {w w' : Observer} {ω η : State} {f : Mask}
  {V : State → ℝ} {z : ℂ} {L : ℕ}

open Selection XY.Square.Dynamic

theorem exposed_profile (hm : Minimizes t K μ ω) (hv : 0 < v) {e : Bool} (h : Detects ω e) :
    ∃ f w, Small f v ∧ Balanced f ∧ RealizesAt t K μ w ω ∧ 0 < w (Potential f) := by
  obtain ⟨D,hd,m,hm',h⟩ := h
  have hu L := (hm' L).1
  obtain ⟨f,hf,hb,he⟩ := Selection.profile e hv m hu
  have ha : Tendsto (average m) atTop (𝓝 ω) := h.congr fun L => (meanRead_eq (hu L)).symm
  obtain ⟨w,hw,ht⟩ := rapid_limit hm hu ha
  refine ⟨f,w,hf,hb,hw,lt_of_lt_of_le (show 0 < v/2*D by positivity) ?_⟩
  apply ge_of_tendsto (ht _ (hf.loc hv.le))
  refine Eventually.of_forall fun i => ?_
  change v/2 * D ≤ Pulse.mean (m i.2) (Potential f i.2) / volume i.2
  rw [he]
  exact mul_le_mul_of_nonneg_left (hm' i.2).2 (by positivity)

theorem rotate_extreme (ht : 0 < t) (he : Extremal t K μ ω)
    (hn : amplitude ω ≠ 0) :
    ∃ η z, ‖z‖ = 1 ∧ ω = phase z η ∧ AlignedState t K μ η ∧
      Extremal t K μ η ∧ 0 < (amplitude η).re := by
  obtain ⟨η,ha,hh,hv⟩ := aligned_choice ht he
  obtain ⟨z,hz,hx⟩ := real_phase ω
  have hu : Agrees η (phase z ω) :=
    fun u h => (hh u h).symm.trans (phase_neutral hz _ u h).symm
  have hp : 0 < (amplitude η).re := hv.symm ▸ norm_pos_iff.mpr hn
  have hr := same_lower ha.minimum (he.1.phase hz) hu ha.condensed (hv.trans hx.symm) hp.ne'
  refine ⟨η,conj z,by simpa,?_,ha,hr.symm ▸ he.phase hz,hp⟩
  rw [hr]
  exact (rotate_inv (fun _ : Cell => z) (fun _ => hz) ω).symm

def Zflat (t K μ : ℝ) (ω : State) :=
  ∀ x e, residue t K μ (jump x (x+step e)) ω = 0

theorem Zflat.transfer (hw : Minimizes t K μ ω) (hη : Minimizes t K μ η)
    (ha : Agrees ω η) (h : Zflat t K μ ω) : Zflat t K μ η :=
  fun x e => (jump_residue hw hη ha _ _).symm.trans (h x e)

theorem detect (ht : 0 < t) (he : Extremal t K μ ω) (hn : amplitude ω ≠ 0)
    (h : ¬ Zflat t K μ ω) : ∃ e, Detects ω e := by
  obtain ⟨η,z,hz,hω,ha,hη,hp⟩ := rotate_extreme ht he hn
  have hm : Agrees ω η := by
    rw [hω]; exact fun u h => phase_neutral hz _ u h
  have hv : ¬Zflat t K μ η := fun hs => h
    (Zflat.transfer hη.1 he.1 (fun u h => (hm u h).symm) hs)
  unfold Zflat at hv
  push Not at hv
  obtain ⟨x,e,he⟩ := hv
  have hh := lt_of_le_of_ne (residue_bounds hη.1 (jump_drive x (x+step e)).patch).1 he.symm
  exact ⟨e,hω.symm ▸ (ha.detects ht hp hη hh).phase hz⟩

theorem Leads.flat (h : Leads t K μ a b c v V ω)
    (ht : 0 < t) (hs : Stays t K a b) (hv : 0 < v) (hp : Plays t K μ V)
    (he : Extremal t K μ ω) (hn : amplitude ω ≠ 0) : Zflat t K μ ω := by
  by_contra hh
  obtain ⟨e,hd⟩ := detect ht he hn hh
  obtain ⟨f,w,hf,hb,hw,hy⟩ := exposed_profile he.1 hv hd
  exact hy.ne (h.zero hs hv.le hp hf hb hw).symm

end Port

end XY.Square.Pulse
