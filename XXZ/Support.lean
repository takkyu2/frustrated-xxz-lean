module

public import XXZ.CutField
public import XXZ.SameScore

/-!
# Full-box support inequality with a uniform real source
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

theorem gap_constant (t K μ h E : ℝ) (L : ℕ) :
    gap t K μ (fun _ : Site L => h) E = gapOp t K μ h E L := by
  rw [gap,tilted,constant_field]; rfl

theorem as_base (hg : FieldGround t K μ h E L φ) :
    Base t K μ (fun _ => h) E φ :=
  ⟨hg.unit,by rw [gap_constant]; exact hg.zero,fun v => by rw [gap_constant]; exact hg.lower v⟩

theorem support (ht : 0 < t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L φ) (hi : UniformWave φ)
    (u : Site L → ℝ) (hu : ∑ i, u i = 0) (w : Wave (Site L)) :
    E * mass w + h * (∑ i, (ev w (pauliX i)).re) +
      h * (∑ i, u i * (ev w (pauliX i)).re) ≤
    energy t K μ L w + 8*h*(∑ i, (u i)^2)*mass w := by
  have hm := hg.modulus ht.le hh.le
  have hx := (as_base hm).absolute ht.le hk hh (plain_modulus _) u w
  have he (i : Site L) : (ev (modulus φ) (pauliX i)).re = 2*(amplitude (inBox L φ)).re := by
    rw [same_source ht.le hk hh hm hg,pauliX,ev_add,hi.destroy,hi.create,Complex.add_re,
      Complex.conj_re,two_mul]
  simp only [he,mul_sub,sum_sub_distrib,gap_energy,← mul_sum,← sum_mul,hu,zero_mul,sub_zero] at hx
  linarith only [hx]

theorem support_all (ht : 0 < t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L φ) (u : Site L → ℝ) (hu : ∑ i, u i = 0)
    (w : Wave (Site L)) :
    E * mass w + h * (∑ i, (ev w (pauliX i)).re) +
      h * (∑ i, u i * (ev w (pauliX i)).re) ≤
    energy t K μ L w + 8*h*(∑ i, (u i)^2)*mass w := by
  obtain ⟨E',v,hv,hi⟩ := uniform_field ht K μ hh.le L
  rw [(as_base hg).unique_E (as_base hv)]
  exact support ht hk hh hv hi u hu w

theorem floor (ht : 0 < t) (hk : |K| ≤ 2*t) (μ : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ᶠ L : ℕ in atTop,
      ∀ u : Site L → ℝ, ∑ i, u i = 0 → ∀ w : Wave (Site L),
        (-(boxPressure t K μ L) - h*(M t K μ+ε))*volume L * mass w +
        h * (∑ i, (ev w (pauliX i)).re) + h * (∑ i, u i * (ev w (pauliX i)).re) ≤
        energy t K μ L w + 8*h*(∑ i, (u i)^2)*mass w := by
  obtain ⟨N,hN⟩ := probe_upper t K μ he
  let h := 1/(N+1:ℝ)
  have hh : 0 < h := by unfold h; positivity
  refine ⟨h,hh,?_⟩
  filter_upwards [eventually_ge_atTop N] with L hl u hu w
  obtain ⟨E,φ,hg,hi⟩ := uniform_field ht K μ hh.le L
  have hr : h ≤ 1 := (div_le_iff₀ (by positivity : 0 < (N:ℝ)+1)).mpr (by simp)
  have hx := hN ⟨L,h,E,φ,hg,hi,hh.le,hr⟩ hl le_rfl
  change 2*(amplitude (inBox L φ)).re ≤ M t K μ + ε at hx
  have hb : (-(boxPressure t K μ L) - h*(M t K μ+ε))*volume L ≤ E := by
    rw [← le_div_iff₀ (volume_pos L),← hg.value hi]
    linarith only [UniformWave.lower hi hg.unit t K μ,mul_le_mul_of_nonneg_left hx hh.le]
  exact le_trans (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_right hb (mass_nonneg w)) _) _) (support ht hk hh hg hi u hu w)

end XY.Square.Profile
