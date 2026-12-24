module

public import XXZ.RotorPressure
public import XXZ.Replicate

/-!
# Schmidt reflection in a real basis without particle reversal
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror



structure Partition (X I : Type) where
  l : I ↪ X
  r : I ↪ X
  dis : ∀ i j, l i ≠ r j
  all : ∀ x, ∃ i, x = l i ∨ x = r i

namespace Partition

variable {X I : Type} (d : Partition X I)

theorem ext_bits {a b : Config X} (h : ∀ i, a (d.l i) = b (d.l i))
    (k : ∀ i, a (d.r i) = b (d.r i)) : a = b := by
  funext x
  obtain ⟨i,rfl|rfl⟩ := d.all x
  · exact h i
  · exact k i

def join (p : Config I × Config I) (x : X) : Bool :=
  decide (∃ i, x = d.l i ∧ p.1 i = true ∨ x = d.r i ∧ p.2 i = true)

@[simp] theorem join_l (p : Config I × Config I) (i) : d.join p (d.l i) = p.1 i := by
  simp [join,d.dis]

@[simp] theorem join_r (p : Config I × Config I) (i) : d.join p (d.r i) = p.2 i := by
  simp [join, fun j => (d.dis j i).symm]

def bits : (Config I × Config I) ≃ Config X where
  toFun := d.join
  invFun a := (a ∘ d.l,a ∘ d.r)
  left_inv := by intro p; apply Prod.ext <;> funext i <;> simp
  right_inv := by intro p; apply d.ext_bits <;> simp

theorem update_l (a b : Config I) (i : I) (q : Bool) :
    Function.update (d.join (a,b)) (d.l i) q = d.join (Function.update a i q,b) := by
  apply d.ext_bits
  · intro j
    by_cases h : j = i <;> simp [h]
  · intro j
    simp [Function.update_of_ne (d.dis i j).symm]

theorem update_r (a b : Config I) (i : I) (q : Bool) :
    Function.update (d.join (a,b)) (d.r i) q = d.join (a,Function.update b i q) := by
  apply d.ext_bits
  · intro j
    simp [Function.update_of_ne (d.dis j i)]
  · intro j
    by_cases h : j = i <;> simp [h]

def pack (ψ : Wave X) : Op I := Matrix.of fun a b => ψ (d.join (a,b))
def unpack (A : Op I) : Wave X := fun σ => A (d.bits.symm σ).1 (d.bits.symm σ).2

@[simp] theorem pack_unpack (A : Op I) : d.pack (d.unpack A) = A := by
  ext a b
  change A (d.bits.symm (d.bits (a,b))).1 (d.bits.symm (d.bits (a,b))).2 = _
  simp

variable [Fintype X] [Fintype I]

theorem pairing (ψ φ : Wave X) :
    ∑ σ, conj (ψ σ) * φ σ = (d.pack φ * (d.pack ψ)ᴴ).trace := by
  rw [← Equiv.sum_comp d.bits (fun σ => conj (ψ σ) * φ σ),Fintype.sum_prod_type]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem mass_pack (ψ : Wave X) : mass ψ = cross (d.pack ψ) 1 1 := by
  have he := d.pairing ψ ψ
  have ht := ev_one ψ
  simp only [ev,one_mulVec] at ht
  rw [ht] at he
  simp only [cross,one_mul,conjTranspose_one,mul_one,← he,Complex.ofReal_re]

def Acting (F : Op X) (A B : Op I) : Prop :=
  ∀ ψ, d.pack (F *ᵥ ψ) = A * d.pack ψ * Bᴴ

variable {d} {F G : Op X} {A B C D : Op I}

theorem Acting.ev (ha : d.Acting F A B) (ψ : Wave X) :
    (XY.ev ψ F).re = cross (d.pack ψ) A B := by
  rw [XY.ev,d.pairing,ha,cross]

theorem Acting.mul (ha : d.Acting F A B) (hb : d.Acting G C D) :
    d.Acting (F * G) (A * C) (B * D) := by
  intro ψ
  rw [← mulVec_mulVec,ha,hb,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable (d)
theorem act_l (i : I) (c : Bool) : d.Acting (ladder (d.l i) c) (ladder i c) 1 := by
  intro ψ
  rw [conjTranspose_one,mul_one]
  ext a b
  change (ladder (d.l i) c *ᵥ ψ) (d.join (a,b)) =
    (ladder i c *ᵥ (fun z => ψ (d.join (z,b)))) a
  rw [ladder_apply,ladder_apply,join_l,update_l]

theorem act_r (i : I) (c : Bool) : d.Acting (ladder (d.r i) c) 1 (ladder i c) := by
  intro ψ
  rw [one_mul]
  ext a b
  change (ladder (d.r i) c *ᵥ ψ) (d.join (a,b)) = _
  rw [ladder_apply,join_r,update_r]
  have he : (d.pack ψ * (ladder i c)ᴴ) a b =
      (ladder i c *ᵥ (fun z => ψ (d.join (a,z)))) b := by
    simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,conjTranspose_apply,
      Complex.star_def,pack,ladder,Matrix.of_apply,apply_ite (starRingEnd ℂ),map_one,map_zero]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp
  rw [he,ladder_apply]


def front (ψ : Wave X) := d.unpack (left (d.pack ψ))
def back (ψ : Wave X) := d.unpack (right (d.pack ψ))

omit [Fintype X] in
@[simp] theorem pack_front (d : Partition X I) (ψ : Wave X) : d.pack (d.front ψ) = left (d.pack ψ) := by simp [front]
omit [Fintype X] in
@[simp] theorem pack_back (d : Partition X I) (ψ : Wave X) : d.pack (d.back ψ) = right (d.pack ψ) := by simp [back]

theorem front_mass (d : Partition X I) (ψ : Wave X) : mass (d.front ψ) = mass ψ := by
  rw [d.mass_pack,d.mass_pack,pack_front,cross_left]

theorem back_mass (d : Partition X I) (ψ : Wave X) : mass (d.back ψ) = mass ψ := by
  rw [d.mass_pack,d.mass_pack,pack_back,cross_right]

end Partition

end XY.Square.Bath
