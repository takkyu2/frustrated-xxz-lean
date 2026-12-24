module

public import XXZ.PhaseWork
public import XXZ.LineClosure

/-!
# Continuous action of finite commutator polynomials on thermodynamic word tables
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


open Expansion Matrix

theorem layer_add (c : Weights) (f g : State) : Expansion.layer c (f+g) = Expansion.layer c f + Expansion.layer c g := by
  funext w
  induction w generalizing f g with
  | nil => simp [Expansion.layer]
  | cons z w ih =>
    simp only [Pi.add_apply,Expansion.layer]
    have he (p q : State) : Expansion.single c (p+q) z = Expansion.single c p z +
        Expansion.single c q z := by
      simp only [Expansion.single,Pi.add_apply,← Finset.sum_add_distrib,← mul_add]
      exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
    rw [show (fun v => f (v++w) + g (v++w)) =
        (fun v => f (v++w)) + (fun v => g (v++w)) from rfl,he,
      show (fun v => f (z::v) + g (z::v)) = (fun v => f (z::v)) + (fun v => g (z::v)) from rfl,ih]
    simp only [Pi.add_apply]
    ring

theorem layer_smul (c : Weights) (r : ℂ) (f : State) : Expansion.layer c (r • f) = r • Expansion.layer c f := by
  funext w
  induction w generalizing f with
  | nil => simp [Expansion.layer]
  | cons z w ih =>
    simp only [Pi.smul_apply,Expansion.layer]
    rw [show (fun v => r • f (z::v)) = r • (fun v => f (z::v)) from rfl,ih]
    simp only [Expansion.single,Pi.smul_apply,smul_eq_mul,mul_add,← mul_sub,← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

def layered (c : Weights) : State →L[ℂ] State where
  toFun := Expansion.layer c
  map_add' := layer_add c
  map_smul' := layer_smul c
  cont := continuous_layer continuous_const continuous_id

structure Generator where
  box : ∀ L, Op (Site L)
  action : State →L[ℂ] State
  read : ∀ {L : ℕ} (x : Site L) (F : Dual L),
    action (readAt x F) = readAt x (Expansion.pull F (box L))

namespace Generator

variable {L : ℕ}

def base (c : Weights) : Generator where
  box := Expansion.total c
  action := layered c
  read x F := Expansion.layer_eq x c F

def bracket (A B : Generator) : Generator where
  box L := adOp (A.box L) (B.box L)
  action := B.action.comp A.action - A.action.comp B.action
  read x F := by
    simp only [sub_apply,ContinuousLinearMap.comp_apply,A.read,B.read]
    funext w
    simp only [readAt,Expansion.pull,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,← map_sub]
    congr 1
    unfold adOp
    noncomm_ring

def combine {ι : Type} (s : Finset ι) (c : ι → ℝ) (A : ι → Generator) : Generator where
  box L := ∑ i ∈ s, (c i : ℂ) • (A i).box L
  action := ∑ i ∈ s, (c i : ℂ) • (A i).action
  read x F := by
    simp only [sum_apply,smul_apply,Generator.read]
    funext w
    simp only [readAt,Expansion.pull,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
      adOp,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,map_sub,map_sum,map_smul,
      ← Finset.sum_sub_distrib,smul_sub]

def powers (A B : Generator) : ℕ → Generator
  | 0 => B
  | n+1 => A.bracket (powers A B n)

theorem powers_box (A B : Generator) (L n : ℕ) :
    (powers A B n).box L = (adOp (A.box L))^[n] (B.box L) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powers,Function.iterate_succ_apply',← ih]; rfl

end Generator

def driver (t K μ h : ℝ) (p : Coeff) :=
  Generator.combine p.support (fun k => 2*p k) fun k =>
    Generator.powers (Generator.base (field t K μ h)) (Generator.base (Expansion.flux t false))
      (2*k+1)

theorem driver_box (t K μ h : ℝ) (p : Coeff) (L : ℕ) :
    (driver t K μ h p).box L =
      ∑ k ∈ p.support, ((2*p k:ℝ):ℂ) •
        (adOp (fieldOp t K μ h L))^[2*k+1] (current t L false) := by
  simp only [driver,Generator.combine,Generator.powers_box,Generator.base,field_total,flux_total]

theorem driver_skew (t K μ h : ℝ) (p : Coeff) (L : ℕ) :
    ((driver t K μ h p).box L)ᴴ = -(driver t K μ h p).box L := by
  rw [driver_box]
  have he (k : ℕ) : (-1:ℂ)^(2*k+1) = -1 := (show Odd (2*k+1) from ⟨k,rfl⟩).neg_one_pow
  simp only [conjTranspose_sum,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    iter_adjoint (field_hermitian _ _ _ _ _) (current_hermitian _ _ _),he,neg_smul,one_smul,smul_neg,Finset.sum_neg_distrib]

end XY.Square.Dynamic
