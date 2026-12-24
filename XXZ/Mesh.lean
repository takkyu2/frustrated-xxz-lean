module

public import XXZ.Midpoint

/-!
# Holomorphic products of equispaced factors and time reflection
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Ray Upper

variable {X : Type} [Fintype X]

def chain (T : ℕ → Op X) : ℕ → Op X
  | 0 => 1
  | k+1 => T k * chain T k

theorem chain_shift (T : ℕ → Op X) (k : ℕ) :
    chain T (k+1) = chain (fun i => T (i+1)) k * T 0 := by
  induction k with
  | zero => simp [chain]
  | succ k ih => rw [chain,ih,chain,mul_assoc]

theorem chain_reflect {n : ℕ} {T U : ℕ → Op X}
    (hr : ∀ i j : ℕ, i + j + 1 = n → (T i)ᴴ = U j) :
    (chain T n)ᴴ = chain U n := by
  induction n generalizing U with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain,conjTranspose_mul,chain_shift U,hr n 0 (by omega),
      ih (U := fun i => U (i+1)) (fun i j h => hr i (j+1) (by omega))]

def center (t : ℝ) (k : ℕ) : ℝ := k*t + 1/2*t

def mesh (D : ℝ → Op X) (t : ℝ) :=
  chain (fun i => exp (t • D (center t i)))

def increment (P : ℝ) (n : ℕ) := P/(n:ℝ)

theorem times_inc {n : ℕ} (hn : 0 < n) (P : ℝ) : n*increment P n = P := by
  have hh : (0:ℝ) < n := by exact_mod_cast hn
  unfold increment
  field_simp

theorem inc_limit {P : ℝ} (hp : 0 < P) : Tendsto (increment P) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_pos hp (by exact_mod_cast hn)

theorem center_mem {t P : ℝ} {n k : ℕ} (ht : 0 < t) (he : n*t = P)
    (hk : k < n) : center t k ∈ Set.Icc 0 P := by
  subst P
  have hh : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
  unfold center
  exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_right hh ht.le]⟩

structure Schedule (D : ℂ → ℝ → Op X) (P : ℝ) (Ω : Set ℂ := right) : Prop where
  diff : ∀ u, Differentiable ℂ (fun z => D z u)
  good : ∃ U : unitary (Op X), ∀ z ∈ Ω, ∀ u t : ℝ, 0 ≤ t →
    Good ((U:Op X) * exp (t • D z u) * star (U:Op X))
  flip : ∀ x u : ℝ, (D x u)ᴴ = D x (P-u)

theorem Schedule.direct {D : ℂ → ℝ → Op X} {P : ℝ} {Ω : Set ℂ}
    (hd : ∀ u, Differentiable ℂ (fun z => D z u))
    (hg : ∀ z ∈ Ω, ∀ u t : ℝ, 0 ≤ t → Good (exp (t • D z u)))
    (hf : ∀ x u : ℝ, (D x u)ᴴ = D x (P-u)) : Schedule D P Ω := by
  refine ⟨hd,⟨1,?_⟩,hf⟩
  simpa using hg

theorem Schedule.transformed {D : ℂ → ℝ → Op X} {P t : ℝ} {n : ℕ}
    {Ω : Set ℂ} {r : ℂ → ℂ}
    (h : Schedule D P Ω) (ht : 0 < t) (he : n*t = P)
    (hr : DifferentiableOn ℂ r right) (hm : ∀ z ∈ right, r z ∈ Ω)
    (hx : ∀ x : ℝ, ∃ y : ℝ, r x = y) :
    ∃ U : ℂ → Op X, Period U ∧ ∀ z, ‖U z‖ = ‖mesh (D (r z)) t n‖ := by
  obtain ⟨V,hv⟩ := h.good
  let v := (V:Op X)
  have h₁ : v * star v = 1 := V.property.2
  have h₂ : star v * v = 1 := V.property.1
  refine ⟨fun z => v * mesh (D (r z)) t n * star v,⟨?_,?_,?_⟩,fun z => ?_⟩
  · have hh : ∀ m, DifferentiableOn ℂ (fun z => mesh (D (r z)) t m) right := by
      intro m
      induction m with
      | zero => exact differentiableOn_const _
      | succ m ih =>
        exact ((mexp_diff _).comp_differentiableOn
          (((h.diff (center t m)).comp_differentiableOn hr).const_smul t)).mul ih
    exact ((differentiableOn_const v).mul (hh n)).mul (differentiableOn_const _)
  · intro z hz
    clear he
    induction n with
    | zero => simpa [mesh,chain,h₁] using (good_one (X := X))
    | succ n ih =>
      have hu := (hv (r z) (hm z hz) (center t n) t ht.le).mul ih
      change Good (v * _ * star v * (v * _ * star v)) at hu
      simpa only [mul_assoc,← mul_assoc (star v) v,h₂,one_mul,mesh,chain] using hu
  · intro x _
    obtain ⟨y,hy⟩ := hx x
    rw [hy]
    have hh : (mesh (D y) t n)ᴴ = mesh (D y) t n := by
      apply chain_reflect
      intro i j hij
      rw [← Matrix.exp_conjTranspose,conjTranspose_smul,star_trivial,h.flip]
      have ha : (i:ℝ)+j+1 = n := by exact_mod_cast hij
      rw [show P-center t i = center t j from by rw [← he,← ha]; unfold center; ring]
    rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,hh,← star_eq_conjTranspose,
      ← star_eq_conjTranspose,star_star,mul_assoc]
  change ‖(V:Op X) * _ * (↑(star V):Op X)‖ = _
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

theorem Schedule.period {D : ℂ → ℝ → Op X} {P t : ℝ} {n : ℕ}
    (h : Schedule D P) (ht : 0 < t) (he : n*t = P) :
    ∃ U : ℂ → Op X, Period U ∧ ∀ z, ‖U z‖ = ‖mesh (D z) t n‖ :=
  h.transformed (r := id) ht he differentiableOn_id (fun _ hz => hz) (fun x => ⟨x,rfl⟩)

end XY.Square.Pulse
