module

public import XXZ.HalfPositive

/-!
# Positive extension of polynomial moments to functions of polynomial growth
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset

variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

abbrev Curve := ℝ → ℝ

def Modest (f : Curve) := ∃ p : P, ∀ x : ℝ, 0 ≤ x → |f x| ≤ p.eval x

variable {f g : Curve}

theorem Modest.zero : Modest 0 := ⟨0,by simp⟩

theorem Modest.const (a : ℝ) : Modest (fun _ => a) := ⟨C |a|,by simp⟩

theorem Modest.bounded (h : ∀ x : ℝ, 0 ≤ x → |f x| ≤ a) : Modest f :=
  ⟨C a,by simpa using h⟩

theorem Modest.add (h : Modest f) (k : Modest g) : Modest (f+g) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p+q,fun x hx => by rw [eval_add]; exact (abs_add_le _ _).trans (add_le_add (hp x hx) (hq x hx))⟩

theorem Modest.mul (h : Modest f) (k : Modest g) : Modest (f*g) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p*q,fun x hx => ?_⟩
  rw [eval_mul,Pi.mul_apply,abs_mul]
  exact mul_le_mul (hp x hx) (hq x hx) (abs_nonneg _) ((abs_nonneg _).trans (hp _ hx))

theorem Modest.scale (h : Modest f) (a : ℝ) : Modest (a • f) := (Modest.const a).mul h

theorem Modest.sub (h : Modest f) (k : Modest g) : Modest (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.scale (-1))

theorem Modest.poly (p : P) : Modest (fun x => p.eval x) := by
  refine ⟨1+p^2,fun x hx => ?_⟩
  rw [eval_add,eval_one,eval_pow,abs_le]
  constructor <;> nlinarith [sq_nonneg (p.eval x-1),sq_nonneg (p.eval x+1)]

def growth : Submodule ℝ Curve where
  carrier := {f | Modest f}
  zero_mem' := Modest.zero
  add_mem' := Modest.add
  smul_mem' r _ h := Modest.scale h r

def realize : P →ₗ[ℝ] growth where
  toFun p := ⟨fun x => p.eval x,Modest.poly p⟩
  map_add' := by intro p q; apply Subtype.ext; funext x; exact eval_add
  map_smul' := by intro r p; apply Subtype.ext; funext x; exact eval_smul _ _ _

def upwards : PointedCone ℝ growth where
  carrier := {f | ∀ x : ℝ, 0 ≤ x → 0 ≤ f.val x}
  zero_mem' := fun _ _ => le_rfl
  add_mem' := fun hf hg x hx => add_nonneg (hf x hx) (hg x hx)
  smul_mem' r _ hf x hx := mul_nonneg r.property (hf x hx)

abbrev Average := Curve →ₗ[ℝ] ℝ

structure Extends (L : Form) (R : Average) : Prop where
  agrees : ∀ p, R (fun x => p.eval x) = L p
  nonneg : ∀ f, Modest f → (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) → 0 ≤ R f

theorem Positive.extend (h : Positive L) : ∃ T, Extends L T := by
  have hin : Function.Injective realize := by
    intro p q he
    exact Polynomial.funext fun x => congrFun (congrArg Subtype.val he) x
  obtain ⟨g,hg⟩ := realize.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hin)
  have hl (p : P) : g (realize p) = p := LinearMap.congr_fun hg p
  let u : growth →ₗ.[ℝ] ℝ := ⟨realize.range,(L.comp g).comp realize.range.subtype⟩
  have hh : ∀ x : u.domain, x.val ∈ upwards → 0 ≤ u x := by
    intro x hx
    change 0 ≤ L (g x.val)
    obtain ⟨p,hp⟩ := (show x.val ∈ realize.range from x.property)
    rw [← hp,hl]
    rw [← hp] at hx
    exact h.nonneg hx
  have hd (y : growth) : ∃ x : u.domain, x.val + y ∈ upwards := by
    obtain ⟨p,hp⟩ := (show Modest y.val from y.property)
    exact ⟨⟨realize p,LinearMap.mem_range_self _ _⟩,fun x hx => by
      change 0 ≤ p.eval x + y.val x
      linarith only [(abs_le.mp (hp _ hx)).1]⟩
  obtain ⟨J,hJ,hp⟩ := riesz_extension upwards u hh hd
  obtain ⟨T,hT⟩ := J.exists_extend
  have ht (y : growth) : T y.val = J y := LinearMap.congr_fun hT _
  refine ⟨T,fun p => ?_,fun f hf he => ?_⟩
  · have he := hJ ⟨realize p,LinearMap.mem_range_self _ _⟩
    change J (realize p) = L (g (realize p)) at he
    rw [hl] at he
    exact (ht _).trans he
  exact (hp ⟨f,hf⟩ he).trans_eq (ht _).symm

end XY.Square.Spectral
