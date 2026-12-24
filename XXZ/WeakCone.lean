module

public import XXZ.Reference

/-!
# Comparison by minorants exact on the flat aligned states
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

theorem Good.bill_eq (h : Good t K μ ω) (hr : Region t K μ) (i : Cell) :
    bill t K μ i ω = 0 :=
  le_antisymm (hr.cap h.minimum i) (sum_nonneg (fun d _ => h.nn hr.pos i d))

theorem Good.nearest (h : Good t K μ ω) (hr : Region t K μ) (i : Cell) (d : Bool) :
    Silent t K μ ω (diff false i (i+XY.step d)) := by
  have he := h.bill_eq hr i
  rw [bill,sum_eq_zero_iff_of_nonneg (fun d _ => h.nn hr.pos i d)] at he
  exact (silent_iff h.minimum (diff_drive ..)).mpr ((h.equation hr.pos i d).symm.trans
    (he d (mem_univ _)))

theorem Good.gradient (h : Good t K μ ω) (hr : Region t K μ) (i j : Cell) :
    Silent t K μ ω (diff false i j) := by
  let f (x : Cell) := Silent t K μ ω (exciter false i - exciter false x)
  have he (a x) : f (x+step a) = f x := by
    apply propext
    have hh := h.nearest hr x a
    unfold f
    unfold diff at hh
    exact ⟨fun hi => by simpa only [sub_sub_sub_cancel_right] using hi.sub hh,
      fun hi => by simpa only [sub_add_sub_cancel] using hi.add hh⟩
  change f j
  rw [constant_of_steps f he j,← constant_of_steps f he i]
  simp [f,Silent.zero]

def Weak (t K μ : ℝ) (V : State → ℝ) :=
  ∃ U, Can t K μ U ∧ (∀ ω, Minimizes t K μ ω → U ω ≤ V ω) ∧
    ∀ ω, Good t K μ ω → U ω = V ω

theorem Can.weak (h : Can t K μ V) : Weak t K μ V :=
  ⟨V,h,fun _ _ => le_rfl,fun _ _ => rfl⟩

namespace Weak

theorem add (h : Weak t K μ V) (k : Weak t K μ U) :
    Weak t K μ (fun ω => V ω + U ω) := by
  obtain ⟨f,hf,hl,he⟩ := h
  obtain ⟨g,hg,hm,hi⟩ := k
  exact ⟨_,hf.add hg,fun _ hw => add_le_add (hl _ hw) (hm _ hw),
    fun _ hw => congrArg₂ (· + ·) (he _ hw) (hi _ hw)⟩

theorem scale (h : Weak t K μ V) (ha : 0 ≤ a) :
    Weak t K μ (fun ω => a * V ω) := by
  obtain ⟨f,hf,hl,he⟩ := h
  exact ⟨_,hf.scale ha,fun _ hw => mul_le_mul_of_nonneg_left (hl _ hw) ha,
    fun _ hw => congrArg (a * ·) (he _ hw)⟩

theorem relax (h : Weak t K μ V) (hle : ∀ ω, Minimizes t K μ ω → V ω ≤ U ω)
    (heq : ∀ ω, Good t K μ ω → V ω = U ω) : Weak t K μ U := by
  obtain ⟨f,hf,hl,he⟩ := h
  exact ⟨f,hf,fun ω hw => (hl ω hw).trans (hle ω hw),fun ω hw => (he ω hw).trans (heq ω hw)⟩

theorem equal (h : Weak t K μ V) (he : ∀ ω, Minimizes t K μ ω → V ω = U ω) :
    Weak t K μ U := h.relax (fun _ hw => (he _ hw).le) (fun _ hw => he _ hw.minimum)

theorem sum {ι : Type} {G : ι → State → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Weak t K μ (G i)) : Weak t K μ (fun ω => ∑ i ∈ s, G i ω) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Can.constant t K μ 0).weak
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Weak


end Iso

end XY.Square.Pulse
