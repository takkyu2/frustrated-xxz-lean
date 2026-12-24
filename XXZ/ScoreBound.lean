module

public import XXZ.PinTest

/-!
# Uniform concentration of arbitrary finite occupation products at small energy excess
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Finset

variable {t K μ h E a ε δ c : ℝ} {L : ℕ} {φ : Wave (Site L)} {m n : Table (Site L)}
  {s : Finset (Site L)} {i : Site L}

structure Close (t K μ h E c : ℝ) (L : ℕ) (m : Table (Site L)) : Prop where
  mem : m ∈ ensembles (Site L)
  uniform : Switch.Uniform m
  gap : slack t K μ h E L m ≤ h*c

theorem Close.weaken (h₁ : Close t K μ h E c L m) (hh : 0 < h) {c' : ℝ} (hc : c ≤ c') :
    Close t K μ h E c' L m :=
  ⟨h₁.mem,h₁.uniform,h₁.gap.trans (mul_le_mul_of_nonneg_left hc hh.le)⟩

theorem Close.pin_le (h₁ : Close t K μ h E (δ*ε) L m)
    (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 < h) (hg : FieldGround t K μ h E L φ)
    (hu : UniformWave φ) (hi : i ∉ s) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hz : Diag.mean (pureMoments (modulus φ)) (pin s i a) = 0) (hδ : Scale s.card ε δ) :
    |Diag.mean m (pin s i a)| ≤ 3*ε := by
  have hd : 0 < δ := Budget.pos hδ
  have he := pin_bound ht hk hh hg hu hi ha hz hδ h₁.mem h₁.uniform
  apply le_of_mul_le_mul_left _ (mul_pos hh hd)
  linarith only [he,h₁.gap]

theorem insert_le (hi : i ∉ s) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hx : |Diag.mean m (pin s i a)| ≤ 3*ε) (hy : |Diag.mean n (pin s i a)| ≤ 3*ε)
    (hz : |Diag.mean m (score s)-Diag.mean n (score s)| ≤ ε) :
    |Diag.mean m (score (insert i s))-Diag.mean n (score (insert i s))| ≤ 22*ε := by
  rw [mean_score_pin m hi a,mean_score_pin n hi a]
  have hu := mul_le_mul_of_nonneg_left hz (by linarith [ha.1] : 0 ≤ 1+3*a)
  have hv := mul_le_mul_of_nonneg_right (by linarith [ha.2] : 1+3*a ≤ 4)
    ((abs_nonneg _).trans hz)
  rw [← abs_of_nonneg (by linarith [ha.1] : 0 ≤ 1+3*a),← abs_mul] at hu
  rw [abs_of_nonneg (by linarith [ha.1] : 0 ≤ 1+3*a)] at hu
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hu.trans hv)
  obtain ⟨h₃,h₄⟩ := abs_le.mp hx
  obtain ⟨h₅,h₆⟩ := abs_le.mp hy
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem uniform_concentration (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {t K μ h E : ℝ}, 0 ≤ t → |K| ≤ 2*t → 0 < h →
      ∀ {L : ℕ} {φ : Wave (Site L)}, FieldGround t K μ h E L φ → UniformWave φ →
      ∀ {m n}, Close t K μ h E c L m → Close t K μ h E c L n →
      ∀ s : Finset (Site L), s.card = r →
        |Diag.mean m (score s)-Diag.mean n (score s)| ≤ ε := by
  induction r generalizing ε with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro t K μ h E _ _ _ L φ _ _ m n hm hn s hs
    obtain rfl := card_eq_zero.mp hs
    have hh : score (∅ : Finset (Site L)) = fun _ => 1 := by funext σ; simp [score]
    rw [hh,Diag.mean_const hm.mem,Diag.mean_const hn.mem,sub_self,abs_zero]
    exact he.le
  | succ r ih =>
    let e := ε / 22
    have hp : 0 < e := by unfold e; positivity
    obtain ⟨c,hc,hb⟩ := ih hp
    obtain ⟨δ,hd⟩ := scale_exists r hp
    refine ⟨min c (δ*e),lt_min hc (mul_pos (Budget.pos hd) hp),?_⟩
    intro t K μ h E ht hk hh L φ hg hu m n hm hn s hs
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
    have hj : (s.erase i).card = r := by rw [card_erase_of_mem hi,hs,Nat.add_sub_cancel]
    have hv := hb ht hk hh hg hu (hm.weaken hh (min_le_left ..))
      (hn.weaken hh (min_le_left ..)) (s.erase i) hj
    have hm' := pure_ensemble (ψ := modulus φ) ((mass_modulus _).trans hg.unit)
    obtain ⟨a,ha,hz⟩ := center_pin hm' (notMem_erase i s)
    rw [← hj] at hd
    have hl := insert_le (notMem_erase i s) ha
      ((hm.weaken hh (min_le_right ..)).pin_le ht hk hh hg hu (notMem_erase i s) ha hz hd)
      ((hn.weaken hh (min_le_right ..)).pin_le ht hk hh hg hu (notMem_erase i s) ha hz hd) hv
    rw [insert_erase hi] at hl
    exact hl.trans_eq (by unfold e; ring)

end XY.Square.Upper
