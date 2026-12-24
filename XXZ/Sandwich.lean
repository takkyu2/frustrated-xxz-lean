module

public import XXZ.CostRule

/-!
# Stable opposite real spin factors on the two sides of a bond
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {S : Type} [Fintype S] {i j k : S}

open Disk
open scoped Matrix.Norms.Operator
variable {a b t s c r : ℝ} {P Q A : Op S}

theorem linear_spin {x y : ℂ} (ha : |a| < 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    1+x*y + (a:ℂ)*(atSpin (Disk.unit false true) x y + atSpin (Disk.unit true false) x y) ≠ 0 := by
  have he : 1+x*y + (a:ℂ)*(atSpin (Disk.unit false true) x y + atSpin (Disk.unit true false) x y) =
      (1-a*Complex.I*x) + (x + a*Complex.I)*y := by
    simp [unit_form,Disk.L,Disk.R]
    ring
  have hn : ‖x+a*Complex.I‖ < ‖1-a*Complex.I*x‖ := by
    have hp : 0 < (1-a^2)*(1-‖x‖^2) := by
      rw [← sq_abs a]
      exact mul_pos (by nlinarith only [ha,abs_nonneg a]) (by nlinarith only [hx,norm_nonneg x])
    apply lt_of_pow_lt_pow_left₀ (n := 2) (norm_nonneg _)
    simp [Complex.sq_norm,Complex.normSq_apply] at hp ⊢
    linarith only [hp]
  rw [he]
  exact linear_ne (norm_pos_iff.mp ((norm_nonneg _).trans_lt hn)) hn.le hy

theorem spin_clear (i : S) (ha : |a| < 1) : Stable (changeBasis (1+a • sx i)) := by
  left
  intro x y hx hy
  change amp _ x y ≠ 0
  have e := site_factor i 1 x y
  rw [put_one,atSpin_one] at e
  rw [amp_add,e,← Complex.coe_smul,amp_smul,sx,amp_add,← local_ladder,← local_ladder,
    site_factor,site_factor,← add_mul,← mul_assoc,← add_mul]
  exact mul_ne_zero (linear_spin ha (hx i) (hy i)) (spectators hx hy _)

theorem stable_multiple (h : Stable A) (ha : 0 < a) : Stable (a • A) := by
  have he (x y : S → ℂ) : symbol (a • A) x y = a * symbol A x y := by
    simp [← Complex.coe_smul,symbol,mul_sum,mul_assoc]
  rcases h with h | h
  · exact Or.inl fun x y hx hy => (he x y).trans_ne
      (mul_ne_zero (by exact_mod_cast ha.ne') (h x y hx hy))
  exact Or.inr fun x y hx hy => by rw [he,h x y hx hy,mul_zero]

theorem sandwich (hp : Stable P) (hq : Stable Q) (ha : 0 < a)
    (he : P*Q = a • (1:Op S)) (h : Generates A) : Generates (P*A*Q) := by
  obtain ⟨f,hf,hd,hs⟩ := h
  refine ⟨fun u => a⁻¹ • (P * f (a*u) * Q),?_,?_,?_⟩
  · simp [hf,he,inv_smul_smul₀ ha.ne']
  · have hh := (hasDerivAt_id' (0:ℝ)).const_mul a
    have hx := ((show HasDerivAt f A (a*0) by simpa using hd).scomp 0 hh)
    simpa [mul_smul_comm,smul_mul_assoc,inv_smul_smul₀ ha.ne'] using!
      (((hx.const_mul P).mul_const Q).const_smul a⁻¹)
  have hl : Tendsto (fun x : ℝ => a*x) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hc : Continuous (fun x : ℝ => a*x) := by fun_prop
    refine ⟨by simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)),?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using mul_pos ha hx
  filter_upwards [hl.eventually hs] with x hx using
    stable_multiple ((hp.mul hx).mul hq) (inv_pos.mpr ha)

end Iso

end XY.Square.Pulse
