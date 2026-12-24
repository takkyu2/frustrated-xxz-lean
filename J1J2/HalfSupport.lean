module

public import J1J2.CrossKernel

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix
open scoped ComplexOrder

variable {X I : Type} [Fintype X] [Fintype I] {t K g : ℝ}
  {d : Cut X I} {ψ : Wave X} {v : Wave I}

/-- The right Schmidt space is at most that of ψ. -/
def WithinHalf (d : Cut X I) (ψ φ : Wave X) :=
  ∀ v, d.pack ψ *ᵥ v = 0 → d.pack φ *ᵥ v = 0

def stableHalf (d : Cut X I) (ψ : Wave X) : Subalgebra ℂ (Op X) where
  carrier := {A | ∀ φ, WithinHalf d ψ φ → WithinHalf d ψ (A *ᵥ φ)}
  add_mem' := by
    intro A B ha hb φ hφ v hv
    rw [add_mulVec]
    change (d.pack (A *ᵥ φ) + d.pack (B *ᵥ φ)) *ᵥ v = _
    rw [add_mulVec,ha _ hφ _ hv,hb _ hφ _ hv,add_zero]
  mul_mem' := by
    intro A B ha hb φ hφ
    rw [← mulVec_mulVec]
    exact ha _ (hb _ hφ)
  zero_mem' := by
    intro φ _ v _
    rw [zero_mulVec]
    exact zero_mulVec _
  one_mem' := by
    intro φ h
    rwa [one_mulVec]
  algebraMap_mem' := by
    intro c φ hφ v hv
    rw [Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec]
    change (c • d.pack φ) *ᵥ v = _
    rw [smul_mulVec,hφ _ hv,smul_zero]

def Knows (R : Subalgebra ℂ (Op X)) (x : X) := ∀ b, ladder x b ∈ R

theorem left_knows (d : Cut X I) (ψ : Wave X) (i : I) :
    Knows (stableHalf d ψ) (d.l i) := by
  intro b φ hφ v hv
  rw [d.act_l i b φ,conjTranspose_one,mul_one,← mulVec_mulVec,hφ v hv,mulVec_zero]

theorem right_knows (d : Cut X I) (ψ : Wave X) (i : I) :
    Knows (stableHalf d ψ) (d.r i) ↔ KernelSite (d.pack ψ) i := by
  constructor
  · intro h v hv b
    have hb : ∀ φ, WithinHalf d ψ φ → WithinHalf d ψ (ladder (d.r i) b *ᵥ φ) := h b
    have he := hb ψ (fun _ => id) v hv
    rwa [d.act_r i b ψ,one_mul,ladder_adj,Bool.not_not,← mulVec_mulVec] at he
  intro h b φ hφ v hv
  rw [d.act_r i b φ,one_mul,ladder_adj,Bool.not_not,← mulVec_mulVec]
  exact hφ _ (h v hv b)

theorem Knows.spin {R : Subalgebra ℂ (Op X)} {x : X} (h : Knows R x) :
    spinZ x ∈ R := R.sub_mem (R.mul_mem (h true) (h false)) (R.smul_mem R.one_mem _)

theorem Knows.edge {R : Subalgebra ℂ (Op X)} {x y : X} (hx : Knows R x)
    (hy : Knows R y) (t K : ℝ) : edgeH t K x y ∈ R := by
  rw [edgeH_eq]
  exact R.add_mem (R.smul_mem (R.add_mem (R.mul_mem (hx true) (hy false))
    (R.mul_mem (hy true) (hx false))) _) (R.smul_mem (R.mul_mem hx.spin hy.spin) _)

/-- Action on the kernel is right multiplication, modulo terms already
preserving the right Schmidt space. -/
def RightAction (d : Cut X I) (ψ : Wave X) (A : Op X) :=
  ∃ B : Op I, ∀ φ, WithinHalf d ψ φ → ∀ v, d.pack ψ *ᵥ v = 0 →
    d.pack (A *ᵥ φ) *ᵥ v = d.pack φ *ᵥ (B *ᵥ v)

namespace RightAction

variable {A B : Op X}

theorem stable (h : A ∈ stableHalf d ψ) : RightAction d ψ A := by
  have ha : ∀ φ, WithinHalf d ψ φ → WithinHalf d ψ (A *ᵥ φ) := h
  exact ⟨0,fun φ hφ v hv => by rw [ha _ hφ _ hv,zero_mulVec,mulVec_zero]⟩

theorem add (h : RightAction d ψ A) (k : RightAction d ψ B) : RightAction d ψ (A+B) := by
  obtain ⟨X,hX⟩ := h
  obtain ⟨Y,hY⟩ := k
  refine ⟨X+Y,fun φ hφ v hv => ?_⟩
  rw [add_mulVec]
  change (d.pack (A *ᵥ φ) + d.pack (B *ᵥ φ)) *ᵥ v = _
  rw [add_mulVec,hX _ hφ _ hv,hY _ hφ _ hv,add_mulVec,mulVec_add]

theorem smul (h : RightAction d ψ A) (c : ℂ) : RightAction d ψ (c • A) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨c • B,fun φ hφ v hv => ?_⟩
  rw [smul_mulVec]
  change (c • d.pack (A *ᵥ φ)) *ᵥ v = _
  rw [smul_mulVec,hB _ hφ _ hv,smul_mulVec,mulVec_smul]

theorem sum {ι : Type} (F : ι → Op X) (s : Finset ι)
    (h : ∀ i, RightAction d ψ (F i)) : RightAction d ψ (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact stable (stableHalf d ψ).zero_mem
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (h a).add ih

theorem right {C : Op I} (h : d.Acting A 1 C) : RightAction d ψ A :=
  ⟨Cᴴ,fun φ _ v _ => by rw [h,one_mul,mulVec_mulVec]⟩

theorem edge_rr (d : Cut X I) (ψ : Wave X) (t K : ℝ) {i j : I} (hn : i ≠ j) :
    RightAction d ψ (edgeH t K (d.r i) (d.r j)) := by
  rw [edgeH_eq]
  exact (((right (d.act_hr hn)).add (right (d.act_hr hn.symm))).smul _).add
    ((right (d.act_zzr i j)).smul _)

theorem of_eigen (h : RightAction d ψ A) {c : ℂ} (he : A *ᵥ ψ = c • ψ) :
    A ∈ stableHalf d ψ := by
  obtain ⟨B,hB⟩ := h
  intro φ hφ v hv
  rw [hB _ hφ _ hv]
  apply hφ
  rw [← hB ψ (fun _ => id) _ hv,he]
  change (c • d.pack ψ) *ᵥ v = _
  rw [smul_mulVec,hv,smul_zero]

end RightAction

end FrustratedXXZ
