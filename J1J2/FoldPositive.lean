module

public import J1J2.SectorProof

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Fold

open Sector Diag

variable {α β : Type} {P : α → Prop} {Q : β → Prop} {ε : ℝ}

/-- Positivity of a quadratic form after an arbitrary (possibly many-to-one) index relabeling
and diagonal congruence, accommodating repeated rows and zero weights. -/
def Positive (B : α → α → ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] {m : Table X}, Rep m →
    ∀ (v : Config X → ℝ) (f : Config X → α),
      0 ≤ Sector.expect m (Matrix.of fun i j => v i*v j*B (f i) (f j))

def Close (P : α → Prop) (A : α → α → ℤ) (ε : ℝ) : Prop :=
  ∃ B : α → α → ℝ, Positive B ∧ ∀ i j, P i → P j → |(A i j:ℝ) - B i j| ≤ ε

variable {B C : α → α → ℝ}

theorem Positive.pull (h : Positive B) (v : β → ℝ) (f : β → α) :
    Positive fun i j => v i*v j*B (f i) (f j) := by
  intro X _ m hm u p
  apply (h hm (fun i => u i*v (p i)) (f ∘ p)).trans_eq
  congr 1
  ext i j
  simp only [Matrix.of_apply,Function.comp_apply]
  ring

theorem Positive.avg (h : Positive B) (k : Positive C) :
    Positive fun i j => (B i j + C i j)/2 := by
  intro X _ m hm v f
  apply (div_nonneg (add_nonneg (h hm v f) (k hm v f)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  simp only [Sector.expect,← sum_add_distrib,Finset.sum_div,Matrix.of_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

variable {A : α → α → ℤ} {M : β → β → ℤ}

theorem Close.pull (h : Close P A ε) (he : 0 ≤ ε) (v : β → ℝ) (f : β → α)
    (hp : ∀ i, Q i → v i ≠ 0 → P (f i))
    (hv : ∀ i, Q i → |v i| ≤ 1)
    (ha : ∀ i j, Q i → Q j → (M i j:ℝ) = v i*v j*(A (f i) (f j):ℝ)) :
    Close Q M ε := by
  obtain ⟨B,hb,hr⟩ := h
  refine ⟨fun i j => v i*v j*B (f i) (f j), Positive.pull hb v f,?_⟩
  intro i j hi hj
  rw [ha i j hi hj,← mul_sub,abs_mul,abs_mul]
  by_cases a : v i = 0
  · simpa [a] using he
  by_cases b : v j = 0
  · simpa [b] using he
  have h1 := mul_le_mul (hv i hi) (hv j hj) (abs_nonneg _) zero_le_one
  rw [one_mul] at h1
  exact (mul_le_mul_of_nonneg_left (hr _ _ (hp i hi a) (hp j hj b))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans (mul_le_of_le_one_left he h1)

theorem Close.avg {A₁ A₂ : α → α → ℤ}
    (h : Close P A₁ ε) (k : Close P A₂ ε)
    (eq : ∀ i j, 2*A i j = A₁ i j + A₂ i j) : Close P A ε := by
  obtain ⟨B,hb,hr⟩ := h
  obtain ⟨C,hc,hs⟩ := k
  refine ⟨fun i j => (B i j+C i j)/2, Positive.avg hb hc,?_⟩
  intro i j hi hj
  have hx : 2*(A i j:ℝ) = (A₁ i j:ℝ) + (A₂ i j:ℝ) := by exact_mod_cast eq i j
  rw [abs_le]
  constructor <;> linarith only [hx,abs_le.mp (hr i j hi hj),abs_le.mp (hs i j hi hj)]

end Fold
end FrustratedXXZ
