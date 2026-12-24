module

public import XXZ.LocalFlow

/-!
# Unitary trials and derivatives of all averaged local words
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


open Matrix Expansion NormedSpace Switch
open scoped Matrix.Norms.Operator
variable {L : ℕ} {m : Table (Site L)} {B : Op (Site L)}

def traceMean (m : Table (Site L)) : Dual L where
  toFun := moment m
  map_add' := moment_add m
  map_smul' := moment_smul m

def adjointPath (B : Op (Site L)) (r : ℝ) := exp (r • -B)

theorem path_adj (hb : Bᴴ = -B) (r : ℝ) : (adjointPath B r)ᴴ = exp (r • B) := by
  rw [adjointPath,← exp_conjTranspose,conjTranspose_smul,conjTranspose_neg,hb,neg_neg,star_trivial]

theorem path_gate (hb : Bᴴ = -B) (r : ℝ) : IsGate (adjointPath B r) := by
  change _ * _ = _
  rw [path_adj hb,adjointPath,smul_neg,← Matrix.exp_add_of_commute (r • B) (-(r • B)) (Commute.refl (r • B)).neg_right,
    add_neg_cancel,NormedSpace.exp_zero]

def dualPath (m : Table (Site L)) (B : Op (Site L)) (r : ℝ) :=
  traceMean (basisChange m (adjointPath B r))

theorem path_deriv (hb : Bᴴ = -B) (m : Table (Site L)) (A : Op (Site L)) (r : ℝ) :
    HasDerivAt (fun s => dualPath m B s A) (dualPath m B r (adOp B A)) r := by
  have hd := ((hasDerivAt_exp_smul_const B r).mul_const A).fun_mul
    (hasDerivAt_exp_smul_const' (-B) r)
  let f : Op (Site L) →L[ℝ] ℂ := (LinearMap.toContinuousLinearMap (traceMean m)).restrictScalars ℝ
  have he := f.hasFDerivAt.comp_hasDerivAt r hd
  have hx (s : ℝ) (U : Op (Site L)) :
      dualPath m B s U = f (exp (s • B) * U * exp (s • -B)) := by
    change moment (basisChange m _) U = moment m _
    rw [basisChange_moment,act,path_adj hb]
    rfl
  simp only [hx,adOp,mul_sub,sub_mul]
  simpa only [Function.comp_def,mul_assoc,neg_mul,mul_neg,sub_eq_add_neg] using! he

def meanRead (F : Dual L) : State := block L fun x => readAt x F

theorem Generator.action_mean (T : Generator) (F : Dual L) :
    T.action (meanRead F) = meanRead (Expansion.pull F (T.box L)) := by
  have he (r : ℝ) (ω : State) : T.action (r • ω) = r • T.action ω :=
    map_smul (T.action.restrictScalars ℝ) r ω
  simp only [meanRead,block,map_sum,he,T.read]

theorem Generator.action_iter (T : Generator) (F : Dual L) (n : ℕ) :
    T.action^[n] (meanRead F) = meanRead (F.comp (nested (T.box L) n)) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,T.action_mean,ih]
    congr 1
    ext A
    simp only [LinearMap.comp_apply,nested_apply,Function.iterate_succ_apply']
    rfl

def motion (m : Table (Site L)) (T : Generator) (r : ℝ) :=
  meanRead (dualPath m (T.box L) r)

theorem motion_deriv (T : Generator) (hb : (T.box L)ᴴ = -T.box L) (m : Table (Site L))
    (n : ℕ) (w : Word Cell) (r : ℝ) :
    HasDerivAt (fun s => T.action^[n] (motion m T s) w)
      (T.action^[n+1] (motion m T r) w) r := by
  simp only [motion,T.action_iter]
  simp only [meanRead,block_apply,readAt,LinearMap.comp_apply,nested_apply]
  apply HasDerivAt.fun_sum
  intro i _
  dsimp only
  rw [Function.iterate_succ_apply']
  simpa only [Complex.real_smul,Complex.ofReal_inv] using!
    (path_deriv hb m ((adOp (T.box L))^[n] (atSite i w)) r).const_mul ((volume L)⁻¹:ℂ)

end XY.Square.Dynamic
