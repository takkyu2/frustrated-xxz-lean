module

public import XXZ.TilePaths

/-!
# Uniform pressure estimate on translates of finite occupation products
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Finset

variable {t K μ h E a ε δ e : ℝ} {L : ℕ} {φ : Wave (Site L)} {m : Table (Site L)}
  {s : Finset (Site L)} {i : Site L}

def Scale (n : ℕ) (ε δ : ℝ) :=
  Budget (degree n) (10^degree n) (2*degree n) (2*(n+1)) ε δ

theorem scale_exists (n : ℕ) (he : 0 < ε) : ∃ δ, Scale n ε δ :=
  budget _ (by positivity) (by positivity) _ he

theorem pin_test (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L φ) (hu : UniformWave φ)
    (hi : i ∉ s) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hz : Diag.mean (pureMoments (modulus φ)) (pin s i a) = 0)
    (he : |e| ≤ 1) (hδ : Scale s.card ε δ) (v : Wave (Site L)) :
    h*δ * Diag.mean (pureMoments v) (tileSum (pin s i a) e) ≤
      (ev v (gapOp t K μ h E L)).re + (h*δ * ε * (2*volume L)) * mass v := by
  obtain ⟨A,D,w,hc,hl,hw,hv,hr⟩ := tile_paths hi ha hu hz he
  have hs := sparse_scope (insert i s)
  rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hs
  have hd (u : Wave (Site L)) : (ev u (Diag.op (tileSum (pin s i a) e))).re =
      (ev (modulus u) (Diag.op (tileSum (pin s i a) e))).re := by
    simp [ev_diag,Diag.mean,Diag.prob_pure,modulus]
  have hx := concentration ht hk hh hg hδ hs hc hl hv hw (diag_hermitian _) hd hr v
  rw [ev_diag,Complex.ofReal_re,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,
    mul_comm (Fintype.card (Site L):ℝ) 2] at hx
  exact hx

theorem mean_mix {X : Type} [Fintype X] (m n : Table X) (a b : ℝ) (F : Config X → ℝ) :
    Diag.mean (a • m + b • n) F = a * Diag.mean m F + b * Diag.mean n F := by
  simp only [Diag.mean,Diag.prob,Diag.entry,Pi.add_apply,Pi.smul_apply,Complex.add_re,
    Complex.smul_re,smul_eq_mul,add_mul,mul_sum,sum_add_distrib,mul_assoc]

theorem pin_total (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L φ) (hu : UniformWave φ)
    (hi : i ∉ s) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hz : Diag.mean (pureMoments (modulus φ)) (pin s i a) = 0)
    (he : |e| ≤ 1) (hδ : Scale s.card ε δ) (hm : m ∈ ensembles (Site L)) :
    h*δ * Diag.mean m (tileSum (pin s i a) e) ≤
      total t K μ L m - h * (2*bias L m) - E + h*δ*ε*(2*volume L) := by
  refine ensemble_induction hm (fun m => h*δ * Diag.mean m (tileSum (pin s i a) e) ≤
    total t K μ L m - h * (2*bias L m) - E + h*δ*ε*(2*volume L))
    (isClosed_le ?_ ?_) ?_ ?_
  · unfold Diag.mean Diag.prob Diag.entry; fun_prop
  · unfold total XY.total pair countPairs joint bias; fun_prop
  · intro x hx y hy u v h₁ h₂ huv
    rw [mean_mix,total_convex,bias_mix]
    linarith only [mul_le_mul_of_nonneg_left hx h₁,mul_le_mul_of_nonneg_left hy h₂,
      congrArg (· * (h*δ*ε*(2*volume L)-E)) huv]
  · intro v hv
    rw [total_pure,bias_pure]
    have hx := pin_test ht hk hh hg hu hi ha hz he hδ v
    rwa [gap_energy,hv,mul_one,mul_one] at hx

def slack (t K μ h E : ℝ) (L : ℕ) (m : Table (Site L)) :=
  (total t K μ L m - h * (2*bias L m) - E) / volume L

theorem pin_bound (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L φ) (hu : UniformWave φ)
    (hi : i ∉ s) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hz : Diag.mean (pureMoments (modulus φ)) (pin s i a) = 0)
    (hδ : Scale s.card ε δ) (hm : m ∈ ensembles (Site L)) (hf : Switch.Uniform m) :
    h*δ * |Diag.mean m (pin s i a)| ≤ slack t K μ h E L m + h*δ*(2*ε) := by
  obtain ⟨e,he,he'⟩ : ∃ e : ℝ, |e| ≤ 1 ∧ |Diag.mean m (pin s i a)| =
      e*Diag.mean m (pin s i a) := by
    rcases le_total 0 (Diag.mean m (pin s i a)) with hx|hx
    · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg hx]⟩
    · exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos hx]⟩
  have hx := pin_total ht hk hh hg hu hi ha hz he hδ hm
  rw [tile_mean (ensemble_family hm) hf] at hx
  rw [he',slack,← sub_le_iff_le_add,le_div_iff₀ (volume_pos L)]
  linarith only [hx]

end XY.Square.Upper
