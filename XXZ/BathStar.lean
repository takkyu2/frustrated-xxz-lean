module

public import XXZ.BathLimit

/-!
# The four-arm variational principle from independent copies
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X} {B : Frame}

def block (p : I) : X ↪ I × X := ⟨fun i => (p,i),fun _ _ e => congrArg Prod.snd e⟩

omit [Fintype X] [Fintype I] in
theorem in_block (p q : I) (w : Word X) :
    Blocks.select q (relabel (block p) w) = if p=q then w else [] := by
  induction w with
  | nil => simp [Blocks.select,relabel]
  | cons z w ih =>
    rw [relabel_cons,Blocks.select,List.filterMap_cons]
    unfold Blocks.select at ih
    rw [show block p z.1 = (p,z.1) from rfl,ih]
    by_cases h : p=q <;> simp only [h,ite_true,ite_false,Prod.mk.eta]

theorem local_word (p : I) (w : Word X) (hm : mass ψ = 1) :
    pureMoments (Blocks.tensor ψ) (relabel (block p) w) = pureMoments ψ w := by
  rw [Blocks.factor,prod_eq_single p]
  · rw [in_block,ite_eq_left rfl]
  · intro q _ hn
    rw [in_block,ite_eq_right hn.symm,pureMoments,wordOp_nil,ev_one,hm,Complex.ofReal_one]
  · simp

theorem local_obs (p : I) (A : Op X) (hm : mass ψ = 1) :
    ev (Blocks.tensor ψ) (extendOp (block p) A) = ev ψ A := by
  rw [← moment_pure,(rep_pure _).embedded]
  simp_rw [local_word p _ hm]
  exact moment_pure ..

theorem local_graft (p : I) (B : Frame) (hm : mass ψ = 1) (i j : X) :
    graft B (Blocks.tensor ψ) (p,i) (p,j) = graft B ψ i j := by
  have h (A D : Probe) :
      obs (Blocks.tensor ψ) A D (p,i) (p,j) = obs ψ A D i j := by
    change obs _ A D (block p i) (block p j) = _
    rw [obs,← probe_ext (block p),← probe_ext (block p),← extend_mul,local_obs p _ hm,obs]
  have hg (A : Probe) : point (Blocks.tensor ψ) A (p,j) = point ψ A j := by
    change point _ A (block p j) = _
    rw [point,← probe_ext (block p),local_obs p _ hm,point]
  simp only [graft,due,h,hg]

theorem bound (B : Frame) (hv : B.v = 2*t) (hc : (B.u = 2*t ∧ B.w = K) ∨ (B.u = K ∧ B.w = 2*t))
    {φ : Wave Arm} (hm : mass φ = 1) {z : ℝ} (hs : ∀ d, z ≤ graft B φ none (some d)) :
    K/2 + z ≤ pressure t K (2*K) := by
  apply limit B hv hc
  intro L _
  refine ⟨Blocks.tensor φ,Blocks.tensor_unit hm,?_⟩
  have he (b : Bool) (x : Site L) :
      z+z ≤ evaluate B true (Blocks.tensor φ) b x := by
    let y := x + project L (step b)
    apply le_trans _ (le_max_right ..)
    change z+z ≤ graft B (Blocks.tensor φ) (x,none) (x,some (b,false)) +
      graft B (Blocks.tensor φ) (y,none) (y,some (b,true))
    rw [local_graft x B hm,local_graft y B hm]
    exact add_le_add (hs _) (hs _)
  apply le_trans _ (sum_le_sum fun b _ => sum_le_sum fun x _ => he b x)
  simp only [volume,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end XY.Square.Bath
