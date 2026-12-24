module

public import XXZ.FarField
public import XXZ.Base
public import XXZ.Compression
public import XXZ.Affinity

/-!
# Pointwise condensation limit at every repulsive particle-hole center
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


variable {ω : State} {t K D : ℝ}

theorem half_rho (ht : 0 < t) (hk : 0 ≤ K) (hm : Minimizes t K (2*K) ω) :
    rho ω = 1/2 := by
  rcases hk.eq_or_lt with rfl|hp
  · simp only [mul_zero] at hm
    have ha := zero_agree ht (show 0 ∈ XY.band t from ⟨by linarith,by linarith⟩)
    have he := ha.fixed hm _ (show Minimizes t 0 0 (holes ω) by simpa using hm.holes)
    rw [rho_holes hm.1.1] at he
    linarith
  exact Mirror.fixed ht.le hp _ hm

theorem transverse_pair (h : TI ω) (hr : rho ω = 1/2) :
    oneBody ω = fun x => transverseKernel ω x + transverseKernel (phase Complex.I ω) x := by
  funext x
  have he : (ω [(0,false),(x,true)]).re = (ω [(0,true),(x,false)]).re := by
    change pair (holes ω) 0 x = pair ω 0 x
    by_cases hz : 0 = x
    · subst x
      change rho (holes ω) = rho ω
      rw [rho_holes h.1,hr]
      norm_num
    exact local_holes_pair h.1 hz
  simp [oneBody,corr,transverseKernel,phase,rotate,wordPhase,he]
  ring

theorem Bound.sum {k l : Cell → ℝ} (h : Bound k D) (g : Bound l D) :
    Bound (fun x => k x + l x) (4*D) := by
  intro A B _ _ a i j u w
  have he : edgeSum (fun x => k x + l x) a i j u w =
      edgeSum k a i j u w + edgeSum l a i j u w := by
    simp only [edgeSum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  nlinarith only [h a i j u w,g a i j u w,sq_nonneg (edgeSum k a i j u w - edgeSum l a i j u w)]

theorem pair_bound (ht : 0 < t) (hk : 0 ≤ K) (hm : Minimizes t K (2*K) ω) :
    Bound (oneBody ω) ((2*t+K)/t) := by
  rw [transverse_pair hm.1 (half_rho ht hk hm)]
  have hp : 0 < weight false t K := by change 0 < 2*t; positivity
  have he : (2*t+K)/t = 4 * (strength false t K / (4*weight false t K)) := by
    simp only [strength,weight,Bool.false_eq_true,ite_false]
    ring
  rw [he]
  intro X Y _ _ a i j u w
  exact Bound.sum (k := transverseKernel ω) (l := transverseKernel (phase Complex.I ω))
    (D := strength false t K / (4*weight false t K))
    (bound false ht.le hk hm hp)
    (bound false ht.le hk (hm.phase Complex.norm_I) hp) a i j u w

theorem corr_real {μ : ℝ} (ht : 0 < t) (h : Minimizes t K μ ω) (x : Cell) :
    corr ω 0 x = (oneBody ω x : ℂ) := by
  have he : ‖corr ω 0 x‖ = (corr ω 0 x).re := Switch.neutral_norm ht h _ (by simp [charge])
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im]
  have hh := Complex.sq_norm (corr ω 0 x)
  rw [he,Complex.normSq_apply] at hh
  nlinarith

theorem pair_limit (ht : 0 < t) (hk : 0 ≤ K) (hm : Minimizes t K (2*K) ω) :
    Tendsto (corr ω 0) cofinite (𝓝 (condensate ω : ℂ)) := by
  have hl := Bound.limit (pair_bound ht hk hm) (oneBody_kernel hm.1)
  have hc : Gram.weight (oneBody ω) = condensate ω := by
    simp only [Gram.weight,condensate,square_window hm.1]
  rw [hc] at hl
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hl).congr'
    (Eventually.of_forall fun x => (corr_real ht hm x).symm)

end XY.Square.Instrument
