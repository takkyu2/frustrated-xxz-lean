module

public import XXZ.Intersect

/-!
# A closed local bound that controls commutators of norm limits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X} {a b : ℝ} {d e : ℕ}

abbrev Probe (X : Type) [Fintype X] := Op X →L[ℂ] Op X

def Tests (a : ℝ) (T : Probe X) := ∀ (d : ℕ) b B, Budget d b B → ‖T B‖ ≤ ((d:ℝ)+1)*b*a

def Tame (a : ℝ) (A : Op X) := 0 ≤ a ∧ ∀ T : Probe X, ∀ b, 0 ≤ b → Tests b T → ‖T A‖ ≤ a*b

theorem Budget.tame (h : Budget d a A) : Tame (((d:ℝ)+1)*a) A :=
  ⟨mul_nonneg (by positivity) h.1,fun _ _ _ ht => ht _ _ _ h⟩

def ad (A : Op X) : Probe X :=
  LinearMap.toContinuousLinearMap ⟨⟨adOp A,ad_linear A⟩,ad_smul A⟩

theorem ad_apply (A B : Op X) : ad A B = adOp A B := rfl

namespace Tame

theorem zero : Tame 0 (0:Op X) := by simpa using (Budget.zero (X := X) 0).tame

theorem mono (h : Tame a A) (he : a ≤ b) : Tame b A :=
  ⟨h.1.trans he, fun T _ hn ht => (h.2 T _ hn ht).trans (mul_le_mul_of_nonneg_right he hn)⟩

theorem bound (h : Tame a A) : ‖A‖ ≤ a * Fintype.card X := by
  refine h.2 (ContinuousLinearMap.id ℂ _) _ (by positivity) ?_
  intro d b B hb
  exact hb.bound.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb.1
    (by simp)) (by positivity))

theorem plus (h : Tame a A) (k : Tame b B) : Tame (a+b) (A+B) := by
  refine ⟨add_nonneg h.1 k.1,?_⟩
  intro T c hn ht
  rw [map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.2 _ _ hn ht) (k.2 _ _ hn ht))

theorem neg (h : Tame a A) : Tame a (-A) :=
  ⟨h.1,fun T c hn ht => by simpa using h.2 T c hn ht⟩

theorem sub (h : Tame a A) (k : Tame b B) : Tame (a+b) (A-B) := by
  rw [sub_eq_add_neg]; exact h.plus k.neg

theorem scale (h : Tame a A) (z : ℂ) : Tame (‖z‖*a) (z • A) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1,?_⟩
  intro T c hn ht
  rw [map_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 T _ hn ht) (norm_nonneg _)

theorem real (h : Tame a A) (z : ℝ) : Tame (|z| * a) (z • A) := by
  simpa [Complex.coe_smul] using h.scale z

theorem adj (h : Tame a A) : Tame a (Aᴴ) := by
  refine ⟨h.1,?_⟩
  intro T c hn ht
  let F : Probe X := LinearMap.toContinuousLinearMap
    (⟨⟨fun v => (T (vᴴ))ᴴ,by intros; simp⟩,by intros; simp [conjTranspose_smul]⟩ :
      Op X →ₗ[ℂ] Op X)
  have he (B) : ‖F B‖ = ‖T (Bᴴ)‖ := l2_opNorm_conjTranspose _
  rw [← he]
  exact h.2 _ _ hn (fun d b B hb => (he _).le.trans (ht _ _ _ hb.adj))

theorem ad_test (h : Tame a A) : Tests (2*a*Fintype.card X) (ad A) := by
  intro d c C hc
  have hp := hc.1
  have ht : Tests (2*((d:ℝ)+1)*c*Fintype.card X) (ad C) := by
    intro n b B hb
    apply (hc.ad hb).bound.trans
    have hk := hb.1
    have he := mul_nonneg (mul_nonneg (mul_nonneg hk hp)
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card X)))
      (show 0 ≤ (d:ℝ)*n+1 by positivity)
    linarith
  have he := h.2 (ad C) _ (by positivity) ht
  rw [ad_apply,adOp, norm_sub_rev] at he
  rw [ad_apply,adOp]
  exact he.trans_eq (by ring)

theorem bracket (h : Tame a A) (k : Tame b B) :
    ‖adOp A B‖ ≤ 2*a*b*Fintype.card X := by
  have ha := h.1
  exact (k.2 _ _ (by positivity) h.ad_test).trans_eq (by ring)

theorem limit {ι : Type*} {p : Filter ι} [p.NeBot] {f : ι → Op X} {c : ι → ℝ}
    (h : ∀ᶠ i in p, Tame (c i) (f i)) (ha : Tendsto c p (𝓝 a))
    (hf : Tendsto f p (𝓝 A)) : Tame a A := by
  refine ⟨ge_of_tendsto ha (h.mono fun _ hi => hi.1),?_⟩
  intro T b hb ht
  exact le_of_tendsto_of_tendsto (((T.continuous.tendsto _).comp hf).norm)
    (ha.mul_const _) (h.mono fun _ hi => hi.2 T b hb ht)

end Tame

end XY.Square.Pulse
