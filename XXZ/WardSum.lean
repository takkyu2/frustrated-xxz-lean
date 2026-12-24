module

public import XXZ.Ward

/-!
# Continuous and discrete row sums in imaginary time
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Finset

theorem integrated {ι : Type} [Fintype ι] {c d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    Tendsto (fun R : ℝ => ∫ s in (0:ℝ)..R, ∑ i, c i * d i * Real.exp (-s*d i))
      atTop (𝓝 (∑ i, c i)) := by
  have hi (R : ℝ) (i : ι) :
      IntervalIntegrable (fun s => c i * d i * Real.exp (-s*d i))
        MeasureTheory.volume 0 R :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have he (R : ℝ) (i : ι) : (∫ s in (0:ℝ)..R, c i * d i * Real.exp (-s*d i)) =
      c i - c i * Real.exp (-R*d i) := by
    have hv (x : ℝ) : HasDerivAt (fun s => -c i * Real.exp (-s*d i))
        (c i * d i * Real.exp (-x*d i)) x := by
      convert ((((hasDerivAt_id' x).neg.mul_const (d i)).exp).const_mul (-c i)) using 1
      simp only [Pi.neg_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hv x) (hi R i)]
    simp
    ring
  simp_rw [intervalIntegral.integral_finsetSum (fun i _ => hi _ i),he]
  apply tendsto_finsetSum
  intro i _
  have hu := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (hd i))
  simpa only [Function.comp_def,id_eq,neg_mul,mul_zero,sub_zero] using
    (hu.const_mul (c i)).const_sub (c i)

theorem exp_quot {d : ℝ} (hd : 0 < d) :
    Tendsto (fun a => a*d*(1-Real.exp (-a*d))⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have he := hasDerivAt_iff_tendsto_slope_zero.mp
    ((((hasDerivAt_id' (0:ℝ)).neg.mul_const d).exp).const_sub 1)
  simp only [Pi.neg_apply,neg_zero,zero_mul,Real.exp_zero,one_mul,neg_one_mul,neg_neg,sub_self,
    zero_add,sub_zero,smul_eq_mul] at he
  have hs := (he.inv₀ hd.ne').const_mul d
  rw [mul_inv_cancel₀ hd.ne'] at hs
  apply Tendsto.congr' _ (hs.mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards with a
  rw [mul_inv_rev,inv_inv]
  ring

theorem discrete {ι : Type} [Fintype ι] {c d : ι → ℝ} {f : ℝ → ℝ}
    (hd : ∀ i, 0 < d i) (hc : (∑ i, c i) ≤ 1)
    (hf : ∀ s : ℝ, f s = ∑ i, c i * d i * Real.exp (-s*d i))
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ f s) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ n : ℕ, a * ∑ k ∈ range n, f (k*a) ≤ 2 := by
  let C := fun a i => c i * (a*d i*(1-Real.exp (-a*d i))⁻¹)
  have hu : Tendsto (fun a => ∑ i, C a i) (𝓝[>] 0) (𝓝 (∑ i, c i)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa only [C,mul_one] using (exp_quot (hd i)).const_mul (c i)
  filter_upwards [hu.eventually (gt_mem_nhds (show (∑ i, c i) < 2 by linarith)),
    self_mem_nhdsWithin] with a ha ha'
  have hp : 0 < a := ha'
  have ht : HasSum (fun k : ℕ => a * f (k*a)) (∑ i, C a i) := by
    have hx (i : ι) : HasSum (fun k : ℕ => a * (c i * d i * Real.exp (-(k*a)*d i))) (C a i) := by
      have hv := hasSum_geometric_of_lt_one (Real.exp_pos (-a*d i)).le
        (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) (hd i)))
      convert hv.mul_left (a * c i * d i) using 1
      · funext k
        rw [← Real.exp_nat_mul,show -(k*a)*d i = k*(-a*d i) by ring]
        ring
      · unfold C
        ring
    simpa only [hf,mul_sum] using hasSum_sum (s := univ) (fun i _ => hx i)
  intro n
  rw [mul_sum]
  refine (ht.summable.sum_le_tsum (range n) (fun k _ => mul_nonneg hp.le (hn _ (by positivity)))).trans ?_
  rw [ht.tsum_eq]
  exact le_of_lt ha

variable {t K μ h E : ℝ} {L : ℕ} {φ : Wave (Site L)}

theorem ward_grid (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L φ) (hr : Plain φ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, ∀ n : ℕ, a*h*∑ k ∈ range n, ∑ j,
      corrY φ (kernel (gapOp t K μ h E L) (k*a)) i j ≤ 2 := by
  rw [eventually_all]
  intro i
  obtain ⟨c,d,hd,hc,hf⟩ := ward_spectrum ht hk hh hg hr i
  have hb : (ev φ (ladder i false)).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    simpa [pureMoments,hg.unit] using moment_bound [(i,false)] φ
  have he := discrete hd (hc.trans_le hb) hf (fun s hs =>
    mul_nonneg hh.le (sum_nonneg fun j _ =>
      corrY_nonneg (source_law ht hk hh hg) hr (source_flow ht hk hg hs) i j))
  simpa only [← mul_sum,mul_assoc] using he

theorem ward_identity (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L φ) (i : Site L) :
    (∀ j s, 0 ≤ s → (delay t K μ h E L φ i j s).im = 0 ∧
      0 ≤ (delay t K μ h E L φ i j s).re) ∧
    Tendsto (fun R : ℝ => ∫ s in (0:ℝ)..R, h * ∑ j, (delay t K μ h E L φ i j s).re)
      atTop (𝓝 (ev φ (ladder i false)).re) := by
  have hm := hg.modulus ht hh.le
  have hr := plain_modulus φ
  have he (j) (s : ℝ) : delay t K μ h E L φ i j s =
      (corrY (modulus φ) (kernel (gapOp t K μ h E L) s) i j:ℂ) :=
    (same_source ht hk hh hg hm _).trans (W_corr hr ((fixed_gap ..).kernel _) i j)
  simp_rw [he,Complex.ofReal_re,Complex.ofReal_im]
  refine ⟨fun j s hs => ⟨trivial,corrY_nonneg (source_law ht hk hh hm) hr (source_flow ht hk hm hs) i j⟩,?_⟩
  obtain ⟨c,d,hd,hc,hf⟩ := ward_spectrum ht hk hh hm hr i
  rw [same_source ht hk hh hg hm,← hc]
  simp_rw [hf]
  exact integrated hd

end XY.Square.Upper
