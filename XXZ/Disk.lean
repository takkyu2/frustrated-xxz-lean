module

public import Mathlib

/-!
# Elementary disk stability, two-variable contraction and closure
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Disk

theorem linear {a b : ℂ} (h : ∀ z : ℂ, ‖z‖ < 1 → a + b * z ≠ 0) :
    ‖b‖ ≤ ‖a‖ := by
  by_contra! hn
  have hb : b ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hn)
  apply h (-a / b) (by rw [norm_div,norm_neg,div_lt_one (norm_pos_iff.mpr hb)]; exact hn)
  field_simp
  ring

theorem linear_ne {a b z : ℂ} (ha : a ≠ 0) (h : ‖b‖ ≤ ‖a‖) (hz : ‖z‖ < 1) :
    a + b*z ≠ 0 := by
  intro he
  have hh : b*z = -a := by rw [eq_neg_iff_add_eq_zero,add_comm,he]
  have hv : ‖b*z‖ < ‖a‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_right (norm_pos_iff.mpr ha) hz)
  rw [hh,norm_neg] at hv
  exact lt_irrefl _ hv

theorem quadratic {a b c : ℂ} (h : ∀ z : ℂ, ‖z‖ < 1 → a + b*z + c*z^2 ≠ 0) :
    ‖c‖ ≤ ‖a‖ := by
  by_contra! hn
  have hc : c ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hn)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*a*c) (show (0:ℕ) < 2 by decide)
  let u := (-b + s)/(2*c)
  let v := (-b - s)/(2*c)
  have hu : a + b*u + c*u^2 = 0 := by
    dsimp [u]
    field_simp
    linear_combination hs
  have hv : a + b*v + c*v^2 = 0 := by
    dsimp [v]
    field_simp
    linear_combination hs
  have he : a = c*(u*v) := by
    dsimp [u,v]
    field_simp
    linear_combination hs
  have hx : 1 ≤ ‖u‖ := le_of_not_gt fun h' => h _ h' hu
  have hy : 1 ≤ ‖v‖ := le_of_not_gt fun h' => h _ h' hv
  rw [he,norm_mul,norm_mul] at hn
  exact hn.not_ge (le_mul_of_one_le_right (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy))

theorem join {a b c d r : ℂ} (hr : ‖r‖ < 1)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → a + b*z + c*w + d*(z*w) ≠ 0) :
    a+d*r ≠ 0 := by
  have ha := h 0 0 (by simp) (by simp)
  refine linear_ne (by simpa using ha) (quadratic (b := b+c) ?_) hr
  intro z hz
  simpa only [add_mul,pow_two,← add_assoc] using h z z hz hz

variable {X : Type}

def Inside (z : X → ℂ) := ∀ i, ‖z i‖ < 1
def Clear (f : (X → ℂ) → ℂ) : Prop :=
  ∀ x y, Inside x → Inside y → f x = 0 → f y = 0
def Regular (f : (X → ℂ) → ℂ) : Prop :=
  (∀ z, Inside z → f z ≠ 0) ∨ ∀ z, Inside z → f z = 0

theorem regular {f : (X → ℂ) → ℂ} : Regular f ↔ Clear f := by
  constructor
  · rintro (h|h) x y hx hy he
    · exact (h x hx he).elim
    exact h y hy
  · intro h
    by_cases hf : ∀ z, Inside z → f z ≠ 0
    · exact Or.inl hf
    push Not at hf
    obtain ⟨x,hx,he⟩ := hf
    exact Or.inr fun _ hy => h _ _ hx hy he

variable [DecidableEq X]

def Multi (f : (X → ℂ) → ℂ) : Prop :=
  ∀ x i, ∃ a b : ℂ, ∀ z, f (Function.update x i z) = a + b*z

theorem Inside.upd {x : X → ℂ} (hx : Inside x) (i : X) {z : ℂ} (hz : ‖z‖ < 1) :
    Inside (Function.update x i z) := by
  intro j
  by_cases h : j = i
  · subst j; simpa
  simpa [Function.update_of_ne h] using hx j

theorem Multi.form {f : (X → ℂ) → ℂ} (hm : Multi f) (x : X → ℂ) (i : X) (z : ℂ) :
    f (Function.update x i z) =
      f (Function.update x i 0) + (f (Function.update x i 1) - f (Function.update x i 0)) * z := by
  obtain ⟨a,b,he⟩ := hm x i
  rw [he,he,he]
  ring

theorem coeff_le {f : (X → ℂ) → ℂ} (h : Regular f) (hm : Multi f) {x : X → ℂ}
    (hx : Inside x) (i : X) :
    ‖f (Function.update x i 1) - f (Function.update x i 0)‖ ≤ ‖f (Function.update x i 0)‖ := by
  rcases h with h|h
  · apply linear
    intro z hz
    rw [← hm.form]
    exact h _ (hx.upd i hz)
  have ha := h _ (hx.upd i (show ‖(0 : ℂ)‖ < 1 by simp))
  have hb := h _ (hx.upd i (show ‖(1 / 2 : ℂ)‖ < 1 by norm_num))
  rw [hm.form,ha,zero_add] at hb
  rw [ha,(mul_eq_zero.mp hb).resolve_right (by norm_num),norm_zero]

theorem clear_of_coeff [Fintype X] {f : (X → ℂ) → ℂ} (hm : Multi f)
    (hl : ∀ x, Inside x → ∀ i, ‖f (Function.update x i 1) - f (Function.update x i 0)‖ ≤
       ‖f (Function.update x i 0)‖) : Clear f := by
  intro x y hx hy hzero
  have move (z : X → ℂ) (hz : Inside z) (he : f z = 0) (i : X) :
      f (Function.update z i (y i)) = 0 := by
    have hn := hl z hz i
    have ha : f (Function.update z i 0) = 0 := by
      by_contra h
      have hn' := linear_ne h hn (hz i)
      rw [← hm.form,Function.update_eq_self] at hn'
      exact hn' he
    have hb := norm_le_zero_iff.mp (hn.trans (le_of_eq (by rw [ha,norm_zero])))
    rw [hm.form,hb,ha,zero_mul,add_zero]
  have hs (s : Finset X) : f (fun i => if i ∈ s then y i else x i) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s hi ih =>
      have hm' : Inside (fun k => if k ∈ s then y k else x k) := by
        intro k; dsimp only; split; exact hy k; exact hx k
      have hu := move _ hm' ih i
      have hh : Function.update (fun k => if k ∈ s then y k else x k) i (y i) =
          (fun k => if k ∈ insert i s then y k else x k) := by
        funext k
        by_cases hk : k = i
        · subst k; simp
        · simp [hk]
      rwa [hh] at hu
  simpa using hs Finset.univ

theorem regular_limit [Fintype X] {ι : Type} {l : Filter ι} [NeBot l]
    {f : ι → (X → ℂ) → ℂ} {g : (X → ℂ) → ℂ}
    (hm : ∀ n, Multi (f n)) (hs : ∀ᶠ n in l, Regular (f n))
    (ht : ∀ x, Tendsto (fun n => f n x) l (𝓝 (g x))) (hg : Multi g) :
    Regular g := by
  rw [regular]
  apply clear_of_coeff hg
  intro x hx i
  exact le_of_tendsto_of_tendsto
    (((ht _).sub (ht _)).norm) (ht _).norm (hs.mono fun n hn => coeff_le hn (hm n) hx i)

end Disk
end XY.Square
