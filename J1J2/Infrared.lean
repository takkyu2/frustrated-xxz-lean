module

public import J1J2.Cost

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

variable {X Y I O : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype O]
  {ω : State} {t K g : ℝ}

def corners (s : Finset Cell) := {p : s × Bool // p.1.val + diagStep p.2 ∈ s}

noncomputable instance (s : Finset Cell) : Fintype (corners s) := by unfold corners; infer_instance

def cornerGrid (s : Finset Cell) : Instrument.Graph s (corners s) where
  site e := e.val.1
  tip e := ⟨_,e.property⟩
  axis e := e.val.2
  inj := fun _ _ he => Subtype.ext he

theorem cover (i : X ↪ Cell) (j : Y ↪ Cell) (a : Bool) :
    ∃ (s : Finset Cell) (_ : s.Nonempty) (v : X ↪ s) (p : Y ↪ bonds s),
      Patch (grid s) (cornerGrid s) (inPatch s) v ∧ (∀ x, (v x).val = i x) ∧
      (∀ y, ((grid s).site (p y)).val = j y) ∧ (∀ y, (grid s).axis (p y) = a) := by
  let r := insert (0:Cell) (Finset.univ.image i ∪
    (Finset.univ.image (fun w : X × Bool => i w.1 + step w.2) ∪
    (Finset.univ.image (fun w : X × Bool => i w.1 - step w.2) ∪
    (Finset.univ.image j ∪ Finset.univ.image (fun y => j y + step a)))))
  let s := r ∪ (Finset.univ.image (fun w : X × Bool => i w.1 + diagStep w.2) ∪
    Finset.univ.image (fun w : X × Bool => i w.1 - diagStep w.2))
  have hr : r ⊆ s := Finset.subset_union_left
  have hd (x b) : i x + diagStep b ∈ s ∧ i x - diagStep b ∈ s := by
    constructor <;> apply Finset.mem_union_right
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,b),Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,b),Finset.mem_univ _,rfl⟩)
  have hi (x) : i x ∈ s := hr (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)))
  have hc (x b) : i x + step b ∈ s ∧ i x - step b ∈ s := by
    constructor <;> apply hr <;> apply Finset.mem_insert_of_mem <;> apply Finset.mem_union_right
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,b),Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(x,b),Finset.mem_univ _,rfl⟩))
  have hj (y) : j y ∈ s ∧ j y + step a ∈ s := by
    constructor <;> apply hr <;> apply Finset.mem_insert_of_mem <;> apply Finset.mem_union_right <;>
      apply Finset.mem_union_right <;> apply Finset.mem_union_right
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩)
  let v : X ↪ s := ⟨fun x => ⟨_,hi x⟩,fun _ _ h => i.injective (congrArg Subtype.val h)⟩
  let p : Y ↪ bonds s := ⟨fun y => ⟨(⟨_,(hj y).1⟩,a),(hj y).2⟩,
    fun _ _ h => j.injective (congrArg (fun e : bonds s => e.val.1.val) h)⟩
  refine ⟨s,⟨0,hr (Finset.mem_insert_self _ _)⟩,v,p,⟨grid_lattice _,fun _ => rfl,?_,?_⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · intro x b
    have hk : (⟨_,(hc x b).2⟩ : s).val + step b ∈ s := by
      change i x - step b + step b ∈ s
      rw [sub_add_cancel]; exact hi x
    exact ⟨⟨⟨(v x,b),(hc x b).1⟩,rfl,rfl⟩,
      ⟨⟨(⟨_,(hc x b).2⟩,b),hk⟩,Subtype.ext (sub_add_cancel (i x) (step b)),rfl⟩⟩
  · intro x b
    have hk : (⟨_,(hd x b).2⟩ : s).val + diagStep b ∈ s := by
      change i x - diagStep b + diagStep b ∈ s
      rw [sub_add_cancel]; exact hi x
    exact ⟨⟨⟨(v x,b),(hd x b).1⟩,rfl,rfl⟩,
      ⟨⟨(⟨_,(hd x b).2⟩,b),hk⟩,Subtype.ext (sub_add_cancel (i x) (diagStep b)),rfl⟩⟩

theorem pairing (q : Bool) (ht : 0 ≤ t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g ≤ 1/2)
    (hw : Minimizer t K g ω) (a : Bool) (i : I ↪ Cell) (j : O ↪ Cell)
    (u : I → ℝ) (w : O → ℝ) :
    4*Instrument.weight q ((1-2*g)*t) ((1-2*g)*K) * edgeSum (kernel q ω) a i j u w ≤
      (1+g)*strength q t K * (∑ x, (u x)^2) +
        Instrument.weight q ((1-2*g)*t) ((1-2*g)*K) * (∑ y, (w y)^2) := by
  obtain ⟨s,hs,v,p,hv,hi,hj,ha⟩ := cover i j a
  have : Nonempty s := hs.to_subtype
  have he := patch_response q hv ht hk hg hu hw u (spread p w)
  rw [correlate q (grid_lattice s) hw.1 _ _ i j u w a v p hi hj ha,spread_square,
    ← mul_assoc] at he
  exact he

/-- Uniform real-space infrared bound valid for both transverse and longitudinal polarizations
and all finitely supported real test functions. -/
theorem infrared (q : Bool) (ht : 0 ≤ t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g ≤ 1/2)
    (hw : Minimizer t K g ω)
    (hp : 0 < Instrument.weight q ((1-2*g)*t) ((1-2*g)*K)) :
    Bound (kernel q ω) ((1+g)*strength q t K / (4*Instrument.weight q ((1-2*g)*t) ((1-2*g)*K))) := by
  intro A B _ _ a i j u w
  let s := edgeSum (kernel q ω) a i j u w
  let y := ∑ x, (w x)^2
  have hy : 0 ≤ y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change s^2 ≤ _ * y
  by_cases hz : y = 0
  · have he (x) : w x = 0 := by
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg (w z))).mp hz x
        (Finset.mem_univ _)
      exact eq_zero_of_pow_eq_zero hh
    simp [s,edgeSum,he,hz]
  have he := pairing q ht hk hg hu hw a i j (fun x => y*u x) (fun z => (2*s)*w z)
  have h1 : edgeSum (kernel q ω) a i j (fun x => y*u x) (fun z => 2*s*w z) = y*(2*s)*s := by
    conv_rhs => rhs; unfold s
    simp only [edgeSum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1] at he
  simp only [mul_pow,← Finset.mul_sum] at he
  change _ ≤ _ + _ * (_ * y) at he
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hy (Ne.symm hz))
  generalize Instrument.weight q ((1-2*g)*t) ((1-2*g)*K) = W at hp he ⊢
  field_simp
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hy (Ne.symm hz))
  linarith

end FrustratedXXZ
