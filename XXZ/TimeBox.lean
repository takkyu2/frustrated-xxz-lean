module

public import XXZ.TimeCompact
public import XXZ.LagTest

/-!
# Ground energy subtraction and the local derivative on a torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Time

open Expansion Finset Set Matrix
open scoped Matrix.Norms.L2Operator

variable {t K μ h E r s y z R D : ℝ} {ω η : State} {u v w : Word Cell}
  {c d : Weights} {F G : ℝ → State} {P Q : TableFlow}

open Upper.Generating Selection Pulse.Iso
variable {q : Box t K μ} {a : Series t K μ η} {L : ℕ}

theorem kernel_deriv {X : Type} [Fintype X] (H : Op X) (s : ℝ) :
    HasDerivAt (Upper.kernel H) (Upper.kernel H s * -H) s := by
  change HasDerivAt (fun r => Upper.kernel H r) _ _
  simpa only [Upper.kernel,neg_smul,Complex.coe_smul,smul_neg] using!
    hasDerivAt_exp_smul_const (-H) s

theorem eval_deriv {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    [IsScalarTower ℝ ℂ U] [FiniteDimensional ℂ U] (ξ : U →ₗ[ℂ] ℂ)
    (Y : ℝ → U) (Z : U) {s : ℝ} (hY : HasDerivAt Y Z s) :
    HasDerivAt (fun r => ξ (Y r)) (ξ Z) s := by
  let f : U →L[ℝ] ℂ := (LinearMap.toContinuousLinearMap ξ).restrictScalars ℝ
  exact f.hasFDerivAt.comp_hasDerivAt s hY

theorem pairing_deriv {X : Type} [Fintype X] (A H B : Op X) (ψ : Wave X) (h : H *ᵥ ψ = 0) (s : ℝ) :
    HasDerivAt (fun r => ev ψ (A * Upper.kernel H r * B))
      (-ev ψ (A * Upper.kernel H s * adOp H B)) s := by
  have hz (C : Op X) : ev ψ (C * H) = 0 := by
    rw [← br_ev,← mulVec_mulVec,h,mulVec_zero,br_zero]
  have ev_neg (D : Op X) : ev ψ (-D) = -ev ψ D := by rw [← neg_one_smul ℂ D,ev_smul]; simp
  have hh : ev ψ (A * (Upper.kernel H s * -H) * B) =
      -ev ψ (A * Upper.kernel H s * adOp H B) := by
    rw [adOp,mul_sub,← mul_assoc _ B H,ev_sub,hz,sub_zero,mul_neg,mul_neg,neg_mul,ev_neg]
    simp only [mul_assoc]
  rw [← hh]
  let ξ : Op X →ₗ[ℂ] ℂ :=
    { toFun := fun Z => ev ψ (A * Z * B)
      map_add' := fun Z W => by rw [mul_add,add_mul,ev_add]
      map_smul' := fun z Z => by rw [Matrix.mul_smul,Matrix.smul_mul,ev_smul]; rfl }
  have hu (Z : Op X) : ξ Z = ev ψ (A * Z * B) := rfl
  simp_rw [← hu]
  exact eval_deriv ξ _ _ (kernel_deriv H s)

def pair (q : Box t K μ) : TableFlow :=
  fun u s => channel (project q.L) q.v (Upper.kernel q.H s) u

theorem pair_zero (q : Box t K μ) (u v : Word Cell) :
    pair q u 0 v = q.state (u++v) := by
  simp [pair,Upper.Generating.channel,Upper.kernel_zero,Box.state,inBox,pureMoments,relabel_append,wordOp_append]

theorem at_zero (L : ℕ) (w : Word Cell) :
    atSite (0 : Site L) w = wordOp (relabel (project L) w) := by
  simp only [atSite,show shiftMap L 0 = project L by funext x; simp [shiftMap]]

theorem read_pair (q : Box t K μ) (u : Word Cell) (s : ℝ) :
    pair q u s = readAt 0 (Expansion.left (value q.v)
      (atSite (0 : Site q.L) u * Upper.kernel q.H s)) := by
  funext v
  rw [readAt,at_zero,at_zero]
  rfl

theorem torus (hq : PureField q) (hr : Zone t K) (u : Word Cell) :
    Solution (field t K μ q.h) (pair q u) where
  small v s hs := channel_bound _ (hq.law hr) (hq.flow hr hs) _ _
  deriv v s _ := by
    have hh : adOp q.H = adOp (fieldOp t K μ q.h q.L) := by
      obtain ⟨E,he,_⟩ := hq
      rw [he,ad_field]
    rw [read_pair q u s,Expansion.layer_eq,field_total,readAt,at_zero,at_zero]
    change HasDerivWithinAt _ (-ev q.v ((wordOp (relabel (project q.L) u) * Upper.kernel q.H s) * adOp (fieldOp t K μ q.h q.L)
      (wordOp (relabel (project q.L) v)))) _ _
    rw [← hh]
    exact (pairing_deriv _ q.H _ q.v q.ground s).hasDerivWithinAt

end Time

end XY.Square
