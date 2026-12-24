module

public import XXZ.ShortField

/-!
# Discrete propagation along straight field segments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Profile

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {L : ℕ}
variable {t K μ E β h r s : ℝ} {f g u : Site L → ℝ}
variable {φ ψ : Wave (Site L)}


open Upper

theorem discrete_bound {N : ℕ} (hn : 0 < N) (D : ℕ → ℝ) (x a b : ℝ)
    (h₀ : x ≤ D 0) (h₁ : D 0 - a - b ≤ D 1)
    (hd : ∀ k : ℕ, k+1 < N → 2*D (k+1) - 2*b ≤ D k + D (k+2)) :
    x - N*a - (N:ℝ)^2*b ≤ D N := by
  have hi (k : ℕ) (hk : k < N) :
      x - k*a - (k:ℝ)^2*b ≤ D k ∧
      D k - a - (2*(k:ℝ)+1)*b ≤ D (k+1) := by
    induction k with
    | zero => simpa using And.intro h₀ h₁
    | succ k ih =>
      obtain ⟨hp,hq⟩ := ih (by omega)
      push_cast
      constructor
      · linarith only [hp,hq]
      · linarith only [hq,hd k hk]
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨hp,hq⟩ := hi n (by omega)
    push_cast
    linarith only [hp,hq]

theorem Base.unique_E (hg : Base t K μ f E φ) (hp : Base t K μ f r ψ) : E = r := by
  have h1 := hg.lower ψ
  have h2 := hp.lower φ
  have h3 := congrArg Complex.re hg.ev_zero
  have h4 := congrArg Complex.re hp.ev_zero
  simp only [gap_energy,hg.unit,hp.unit,mul_one,Complex.zero_re] at h1 h2 h3 h4
  linarith only [h1,h2,h3,h4]

theorem Base.segment (hg : Base t K μ f E φ) (ht : 0 ≤ t) (hk : |K| ≤ 2*t)
    (hh : 0 < h) (hf : ∀ i, h ≤ f i) (hr : Plain φ) (u : Site L → ℝ)
    (he : ∀ i, h ≤ f i + u i) {E' : ℝ} (hp : Base t K μ (fun i => f i + u i) E' ψ) :
    E - (ev φ (field u)).re - 2*(∑ i, (u i)^2)/h ≤ E' := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(∑ i, |u i|)/h)
  have hn : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  let d := (N:ℝ)⁻¹
  have hdn : N*d = 1 := mul_inv_cancel₀ hn.ne'
  have hd : 0 < d := by unfold d; positivity
  have hs : 2*|d| * (∑ i, |u i|) ≤ h := by
    rw [abs_of_pos hd,show 2*d*(∑ i, |u i|) = 2*(∑ i, |u i|) / N by unfold d; ring]
    rw [div_le_iff₀ hn,mul_comm h]
    exact ((div_lt_iff₀ hh).mp hN).le
  let F : ℕ → Site L → ℝ := fun k i => f i + k*d*u i
  choose D v hv using fun k => base_exists t K μ (F k)
  have hz : F 0 = f := by ext; simp [F]
  have hend : F N = (fun i => f i + u i) := by ext; simp [F,hdn]
  have h0 : E = D 0 := hg.unique_E (show Base t K μ f (D 0) (v 0) from hz ▸ hv 0)
  have hlast : E' = D N := hp.unique_E (show Base t K μ _ (D N) (v N) from hend ▸ hv N)
  have hb (k : ℕ) (hk : k ≤ N) (i) : h ≤ F k i := by
    have hb : k*d ≤ 1 := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hd.le).trans_eq hdn
    unfold F
    nlinarith [mul_nonneg (show (0:ℝ) ≤ k*d by positivity) (sub_nonneg.mpr (he i)),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (hf i))]
  let B := 2*(∑ i, (u i)^2)/h
  have h1 : D 0 - d*(ev φ (field u)).re - d^2*B ≤ D 1 := by
    rw [← h0]
    exact hg.step ht hk hh hf hr u hs (hv 1) (fun i => by simp [F])
  have h2 (k : ℕ) (hkn : k+1 < N) : 2*D (k+1) - 2*(d^2*B) ≤ D k + D (k+2) := by
    have hfk := hb _ hkn.le
    have hm := (hv (k+1)).mod ht (fun i => hh.le.trans (hfk i))
    have hl := hm.step ht hk hh hfk (plain_modulus _) u
      (s := -d) (by rwa [abs_neg]) (hv k) (fun i => by unfold F; push_cast; ring)
    have hu := hm.step ht hk hh hfk (plain_modulus _) u hs (hv (k+2))
      (fun i => by unfold F; push_cast; ring)
    unfold B
    linarith only [hl,hu]
  have ha := discrete_bound (N := N) (by exact_mod_cast hn) D E _ _ h0.le h1 h2
  rw [← mul_assoc,hdn,one_mul,← mul_assoc,← mul_pow,hdn,one_pow,one_mul,← hlast] at ha
  exact ha

end XY.Square.Profile
