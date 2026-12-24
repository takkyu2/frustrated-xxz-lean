module

public import XXZ.ResMid
public import XXZ.OrbitCone

/-!
# Extremal reduction for upper bounds on stationary weights
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r R ε : ℝ}

variable {d : Bool}

variable {C : Spot}

variable {η ξ : State} {x y : Cell}

theorem residue_usc (ha : Drive d A) (t K μ : ℝ) :
    UpperSemicontinuousOn (residue t K μ A) {ω | Minimizes t K μ ω} := by
  apply upperSemicontinuousOn_ciInf (f := rest t K μ A)
  · exact fun ω h => ⟨0,Set.forall_mem_range.mpr fun n => (rest_bounds h ha.patch n).1⟩
  exact fun n => (rest_cont ha _ _ _ n).upperSemicontinuousOn

theorem ordinate_mid (hm : Mid ω η ξ) :
    ordinate ω = (ordinate η + ordinate ξ)/2 := by
  rw [← hm.eq]
  simp only [ordinate,Pi.add_apply,Pi.smul_apply,Complex.mul_re,Complex.sub_im,Complex.sub_re,
    Complex.add_re,Complex.add_im,Complex.smul_im,Complex.smul_re,smul_eq_mul]
  ring

theorem raise_residue (ha : Drive d A) (c : ℝ) (hw : Minimizes t K μ ω) :
    ∃ η, Extremal t K μ η ∧ residue t K μ A ω + c * ordinate ω ≤
      residue t K μ A η + c * ordinate η := by
  let S := {ω | Minimizes t K μ ω}
  let f := fun ω => residue t K μ A ω + c * ordinate ω
  have hc := min_compact t K μ
  have hh : UpperSemicontinuousOn f S := (residue_usc ha _ _ _).add
    (continuous_const.mul ordinate_cont).continuousOn.upperSemicontinuousOn
  obtain ⟨v,hv,hmax⟩ := hh.exists_isMaxOn ⟨ω,hw⟩ hc
  let T := {θ | θ ∈ S ∧ f v ≤ f θ}
  have he : T = ⋂ n, {θ | θ ∈ S ∧ f v ≤ rest t K μ A n θ + c*ordinate θ} := by
    ext θ
    simp only [T,Set.mem_ofPred_eq,Set.mem_iInter]
    refine ⟨fun h n => ⟨h.1,h.2.trans (add_le_add_left (residue_le h.1 ha.patch n) _)⟩,
      fun h => ⟨(h 0).1,?_⟩⟩
    exact ge_of_tendsto ((residue_limit (h 0).1 ha.patch).add_const _)
      (Eventually.of_forall fun n => (h n).2)
  have ht : IsCompact T := by
    refine hc.of_isClosed_subset ?_ (show T ⊆ S from fun _ h => h.1)
    rw [he]
    exact isClosed_iInter fun n => hc.isClosed.isClosed_le continuousOn_const
      ((rest_cont ha _ _ _ n).add (continuous_const.mul ordinate_cont).continuousOn)
  obtain ⟨θ,⟨hθ,hf⟩,_,hp⟩ := peak ht (show v ∈ T from ⟨hv,le_rfl⟩)
    (f := fun _ => 0) continuous_const (fun _ _ _ _ => by norm_num)
  refine ⟨θ,⟨hθ,?_⟩,(hmax hw).trans hf⟩
  intro η ξ hη hξ hm
  have hl : f θ = (f η + f ξ)/2 := by
    unfold f
    rw [residue_mid hθ hη hξ hm ha,ordinate_mid hm]
    ring
  exact hp η ⟨hη,by linarith only [hl,hf,show f ξ ≤ f v from hmax hξ]⟩
    ξ ⟨hξ,by linarith only [hl,hf,show f η ≤ f v from hmax hη]⟩ hm

theorem ordinate_le (hw : Minimizes t K μ ω) : ordinate ω ≤ M t K μ :=
  (transverse_i hw).ge.trans (hw.phase Complex.norm_I).le_M

theorem ord_norm (hw : Minimizes t K μ ω) : ordinate ω ≤ 2*‖amplitude ω‖ := by
  rw [ordinate_eq hw.1.1]
  linarith only [(abs_le.mp (Complex.abs_im_le_norm (amplitude ω))).1]


end XY.Square.Pulse
