module

public import XXZ.PairPaths
public import XXZ.Wrap

/-!
# Sparse translates of the two paths and the signed sum they realize
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Finset

variable {L : ℕ} {φ : Wave (Site L)} {m : Table (Site L)} {s : Finset (Site L)}
    {i : Site L} {a e : ℝ}

def slide (x : Site L) := (Equiv.addLeft x).toEmbedding

def scope (s : Finset (Site L)) (u : Site L × Bool) := s.map (slide u.1)

theorem sparse_scope (s : Finset (Site L)) : Sparse (scope s) (2*s.card) := by
  refine ⟨by positivity,?_,?_⟩
  · intro i
    simp only [scope,card_map]
    linarith only [Nat.cast_nonneg (α := ℝ) s.card]
  intro f _
  rw [Fintype.sum_prod_type]
  simp only [scope,Fintype.sum_bool,sum_map,← two_mul,← mul_sum]
  rw [sum_comm]
  have he (i : Site L) : ∑ j, f (slide j i) = ∑ j, f j :=
    Equiv.sum_comp (Equiv.addRight i) f
  simp_rw [he,sum_const,nsmul_eq_mul,mul_assoc]
  exact le_rfl

theorem uniform_modulus (hi : UniformWave φ) : Switch.Uniform (pureMoments (modulus φ)) := by
  intro z
  have he : move (Equiv.addLeft z) (modulus φ) = modulus φ := by
    change modulus (translate L z φ) = _
    rw [hi z]
  funext w
  have hv := move_moment (Equiv.addLeft z) (modulus φ) w
  rw [he] at hv
  exact hv

def tileSum (F : Config (Site L) → ℝ) (e : ℝ) (σ : Config (Site L)) :=
  e * ∑ x, F (σ ∘ slide x)

theorem tile_mean (hm : Rep m) (hu : Switch.Uniform m) (F : Config (Site L) → ℝ) (e : ℝ) :
    Diag.mean m (tileSum F e) = e * (volume L * Diag.mean m F) := by
  have he (x : Site L) : Diag.mean m (fun σ => F (σ ∘ slide x)) = Diag.mean m F := by
    rw [← Diag.mean_pull hm (slide x),slide,hu x]
  unfold tileSum
  rw [Diag.mean_mul,Diag.mean_sum (F := fun x σ => F (σ ∘ slide x))]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,volume]

theorem tile_diag (s : Finset (Site L)) (i : Site L) (a e : ℝ) :
    (e:ℂ) • (∑ x, Diag.op (pin (s.map (slide x)) (slide x i) a)) =
      Diag.op (tileSum (pin s i a) e) := by
  ext σ τ : 1
  by_cases he : σ = τ
  · subst τ
    simp [Diag.op,tileSum,Matrix.sum_apply,pin_map]
  · simp [Diag.op,he,Matrix.sum_apply]

def degree (n : ℕ) := 6*n+3

theorem tile_paths (hi : i ∉ s) (ha : a ∈ Set.Icc (0:ℝ) 1) (hu : UniformWave φ)
    (hz : Diag.mean (pureMoments (modulus φ)) (pin s i a) = 0) (he : |e| ≤ 1) :
    let k := degree s.card
    ∃ (A : Site L × Bool → ℂ → Op (Site L)) (D : Site L × Bool → Op (Site L))
      (w : Site L × Bool → ℂ), (∀ v, Curve k (10^k) (A v) (D v)) ∧
      (∀ v, SlopeSupport (scope (insert i s) v) (2*k) (D v)) ∧ (∀ v, ‖w v‖ ≤ 10^k) ∧
      (∀ v, ev (modulus φ) (A v 1) = 0) ∧
      (∑ v, w v • A v 1) = Diag.op (tileSum (pin s i a) e) := by
  have hs (x : Site L) : Diag.mean (pureMoments (modulus φ))
      (pin (s.map (slide x)) (slide x i) a) = 0 := by
    have hm := Diag.mean_pull (rep_pure (modulus φ)) (slide x) (pin s i a)
    simp_rw [← pin_map] at hm
    rw [← hm,slide,uniform_modulus hu x,hz]
  have hb (v : Site L × Bool) := pair_paths
    (show slide v.1 i ∉ s.map (slide v.1) by simpa using hi)
    ha (plain_modulus φ) (hs v.1) v.2
  simp only [card_map] at hb
  choose A D w hc hd hw hv hf using hb
  refine ⟨A,D,fun v => (e:ℂ)*w v,hc,?_,?_,hv,?_⟩
  · intro v
    rw [scope,map_insert]
    exact hd v
  · intro v
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (hw v)
  · simp_rw [mul_smul,hf,← Finset.smul_sum]
    rw [Fintype.sum_prod_type]
    simp only [pair_sum]
    exact tile_diag s i a e

end XY.Square.Upper
