module

public import XXZ.Concentration

/-!
# Products of bounded one-site ladder paths
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] {k l : ℕ} {B C : ℝ}
    {P Q : ℂ → Op X} {D E : Op X} {s u : Finset X}

theorem Curve.mul (h : Curve k B P D) (g : Curve l C Q E) :
    Curve (k+l) (B*C) (fun z => P z * Q z) (D+E) := by
  refine ⟨h.line.mul g.line,fun r => (h.real r).mul (g.real r),by rw [h.zero,g.zero,one_mul],
    h.diff.fun_mul g.diff,?_,h.small.mul g.small⟩
  simpa only [h.zero,g.zero,mul_one,one_mul] using! h.slope.fun_mul g.slope

def Produces (s : Finset X) (k : ℕ) (V : Op X) :=
  ∃ (A : ℂ → Op X) (D : Op X) (w : ℂ), Curve k (10^k) A D ∧
    SlopeSupport s (2*k) D ∧ ‖w‖ ≤ 10^k ∧ w ≠ 0 ∧ w • A 1 = V

theorem Produces.one (s : Finset X) : Produces s 0 1 := by
  refine ⟨fun _ => 1,0,1,⟨Line.const good_one,fun _ => fixed_one,rfl,
    differentiable_const _,hasDerivAt_const _ _,?_⟩,?_,by simp,one_ne_zero,one_smul ..⟩
  · rw [pow_zero]; exact Small.one
  · simpa using SlopeSupport.zero s

theorem Produces.mul (h : Produces s k D) (g : Produces s l E) :
    Produces s (k+l) (D*E) := by
  obtain ⟨A,U,w,hc,hs,hw,h₀,rfl⟩ := h
  obtain ⟨B,V,z,gc,gs,gz,g₀,rfl⟩ := g
  refine ⟨_,_,w*z,by rw [pow_add]; exact hc.mul gc,?_,?_,mul_ne_zero h₀ g₀,?_⟩
  · rw [Nat.cast_add,mul_add]; exact hs.sum gs
  · rw [pow_add,norm_mul]
    exact mul_le_mul hw gz (norm_nonneg _) (by positivity)
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem Produces.weaken (h : Produces s k D) (hs : s ⊆ u) (hk : k ≤ l) :
    Produces u l D := by
  obtain ⟨A,U,w,hc,hd,hw,h₀,rfl⟩ := h
  have hn : (10:ℝ)^k ≤ 10^l := pow_le_pow_right₀ (by norm_num) hk
  exact ⟨A,U,w,⟨hc.line.mono hk,hc.real,hc.zero,hc.diff,hc.slope,
    hc.small.weaken (by positivity) hn⟩,hd.weaken hs (by gcongr),hw.trans hn,h₀,rfl⟩

theorem signed_small (i : X) (b : Bool) : Small (signed i b) 1 := by
  intro v
  cases b
  · simpa [signed] using ladder_contracts i false v
  · simpa [signed,Matrix.neg_mulVec,mass] using ladder_contracts i true v

theorem path_ladder {i : X} (hi : i ∈ s) (b : Bool) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 2)
    {w : ℂ} (hw : ‖w‖ ≤ 10) (h₀ : w ≠ 0) :
    Produces s 1 (w • (1 + (a:ℂ) • signed i b)) := by
  let U := (a:ℂ) • signed i b
  have hn : ‖(a:ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.1]
    exact ha.2
  refine ⟨pulse U,U,w,⟨ladder_line i b ha.1,fun r =>
    fixed_one.add (((fixed_signed i b).smul (Complex.conj_ofReal a)).smul (Complex.conj_ofReal r)),
    by simp [pulse],?_,?_,?_⟩,?_,by simpa using hw,h₀,by simp [pulse,U]⟩
  · unfold pulse
    fun_prop
  · simpa only [one_smul,pulse] using! ((hasDerivAt_id' (0:ℂ)).smul_const U).const_add (1:Op X)
  · have hp : ‖point 1‖ ≤ 2 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [Complex.sq_norm]
      norm_num [Complex.normSq_apply,point]
    have hu := (signed_small i b).scale (a:ℂ)
    have he := Small.one.add (hu.scale (point 1))
    apply he.weaken (by positivity)
    rw [abs_of_nonneg (by positivity : 0 ≤ ‖point 1‖ * (‖(a:ℂ)‖ * 1)),abs_one,pow_one,mul_one]
    linarith only [mul_le_mul hp hn (norm_nonneg _) (by norm_num)]
  · rw [Nat.cast_one,mul_one]
    exact SlopeSupport.signed hi b _ hn

end XY.Square.Upper
