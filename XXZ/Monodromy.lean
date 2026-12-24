module

public import XXZ.Mesh
public import XXZ.Crossing

/-!
# Telescoping the moving frame over a period
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {M D Q : ℂ → Op X} {P a δ : ℝ}

def product (Q : ℂ → Op X) (D : ℝ → Op X) (t : ℝ) :=
  chain (fun i => sample Q (D (center t i)) (center t i) t)

theorem product_eq (Q : ℂ → Op X) (D : ℝ → Op X) (t : ℝ) (n : ℕ) :
    product Q D t n = frame Q (n*t) * mesh D t n * back Q 0 := by
  induction n with
  | zero => simp [product,chain,frame,back,mesh,cancel_exp]
  | succ n ih =>
    change sample Q (D (center t n)) (center t n) t * product Q D t n =
      frame Q (↑(n+1)*t) * (exp (t • D (center t n)) * mesh D t n) * back Q 0
    rw [ih,sample,show center t n + 1/2*t = ↑(n+1)*t by
      unfold center; push_cast; ring,
      show center t n + -(1/2)*t = n*t by unfold center; ring]
    have hc : back Q (n*t) * frame Q (n*t) = 1 := cancel_neg _
    simp only [mul_assoc,← mul_assoc (back Q (n*t)) (frame Q (n*t)),hc,one_mul]

def Endpoints (Q : ℂ → Op X) (P : ℝ) :=
  (Q (P:ℂ))ᴴ = -Q P ∧ (Q (0:ℂ))ᴴ = -Q 0

theorem Endpoints.transfer (hq : Endpoints Q P) {n : ℕ} {t : ℝ}
    (he : n*t = P) (D : ℝ → Op X) : ‖product Q D t n‖ = ‖mesh D t n‖ := by
  have un (A : Op X) (ha : Aᴴ = -A) : exp A ∈ unitary (Op X) := by
    have h : star (exp A) = exp (-A) := by rw [star_eq_conjTranspose,← exp_conjTranspose,ha]
    exact ⟨by rw [h,cancel_neg],by rw [h,cancel_exp]⟩
  let U : unitary (Op X) := ⟨frame Q P,un _ hq.1⟩
  let V : unitary (Op X) := ⟨back Q 0,un _ (by simp [hq.2])⟩
  rw [product_eq,he]
  change ‖(U:Op X) * mesh D t n * (V:Op X)‖ = _
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

theorem mesh_upper {t : ℝ} {n : ℕ} {D : ℝ → Op X} (hq : Endpoints Q P)
    (ht : 0 < t) (he : n*t = P)
    (hu : ∀ i ∈ Set.Icc 0 P, ∀ ψ, mass (sample Q (D i) i t *ᵥ ψ) ≤
      Real.exp (a*t)^2 * mass ψ) :
    ‖mesh D t n‖ ≤ Real.exp (P*a) := by
  rw [← hq.transfer he]
  suffices hh : ∀ k ≤ n, ‖product Q D t k‖ ≤ Real.exp (k*t*a) by
    simpa only [he] using hh n le_rfl
  intro k
  induction k with
  | zero => simp [product,chain]
  | succ k ih =>
    intro hk
    change ‖sample Q (D (center t k)) (center t k) t * product Q D t k‖ ≤ _
    apply (norm_mul_le _ _).trans
    have hh := norm_by_mass (Real.exp_pos _).le (hu _ (center_mem ht he hk))
    apply (mul_le_mul hh (ih (Nat.le_of_succ_le hk)) (norm_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    push_cast
    exact le_of_eq (congrArg _ (by ring))

theorem mesh_lower {t : ℝ} {n : ℕ} {D : ℝ → Op X} (hq : Endpoints Q P)
    (ht : 0 < t) (he : n*t = P) {Z : ℝ → Op X}
    (h₀ : ∃ ψ, mass ψ = 1 ∧ 0 ≤ val ψ (Z 0))
    (hl : ∀ i ∈ Set.Icc 0 P, ∀ ψ, 0 ≤ val ψ (Z (i + -(1/2)*t)) →
      0 ≤ val (sample Q (D i) i t *ᵥ ψ) (Z (i + (1/2)*t)) ∧
      Real.exp (a*t)^2 * mass ψ ≤ mass (sample Q (D i) i t *ᵥ ψ)) :
    Real.exp (P*a) ≤ ‖mesh D t n‖ := by
  obtain ⟨ψ,hψ,h₀⟩ := h₀
  rw [← hq.transfer he]
  suffices hh : ∀ k ≤ n, 0 ≤ val (product Q D t k *ᵥ ψ) (Z (k*t)) ∧
      Real.exp (k*t*a)^2 ≤ mass (product Q D t k *ᵥ ψ) by
    have hm := (hh n le_rfl).2.trans (mass_bound _ _)
    rw [he,hψ,mul_one] at hm
    exact le_of_sq_le_sq hm (norm_nonneg _)
  intro k
  induction k with
  | zero => simp [product,chain,hψ,h₀]
  | succ k ih =>
    intro hk
    obtain ⟨hi,hm⟩ := ih (Nat.le_of_succ_le hk)
    have hw := hl _ (center_mem ht he hk) (product Q D t k *ᵥ ψ)
    rw [show center t k + -(1/2)*t = k*t by unfold center; ring,
      show center t k + 1/2*t = ↑(k+1)*t by unfold center; push_cast; ring] at hw
    rw [product,chain,← Matrix.mulVec_mulVec]
    refine ⟨(hw hi).1,le_trans ?_ (hw hi).2⟩
    rw [show (↑(k+1):ℝ)*t*a = a*t + k*t*a by push_cast; ring,Real.exp_add,mul_pow]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)

end XY.Square.Pulse
