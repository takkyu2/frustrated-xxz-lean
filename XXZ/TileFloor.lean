module

public import XXZ.Support

/-!
# Finite-field variational estimates for restricted ensembles and discrete gradients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] {L : ℕ}
variable {t K μ h E : ℝ}


def Floor (t K μ h E : ℝ) (L : ℕ) := ∀ u : Site L → ℝ, ∑ i, u i = 0 →
  ∀ w : Wave (Site L), E * mass w + h*(∑ i, (ev w (pauliX i)).re) +
    h*(∑ i, u i * (ev w (pauliX i)).re) ≤
    energy t K μ L w + 8*h*(∑ i, (u i)^2)*mass w

theorem sum_total (t K μ : ℝ) (m : ι → Table (Site L)) :
    total t K μ L (∑ j, m j) = ∑ j, total t K μ L (m j) := by
  have he (s : Finset ι) : total t K μ L (∑ j ∈ s, m j) = ∑ j ∈ s, total t K μ L (m j) := by
    induction s using Finset.induction_on with
    | empty => simp [total,XY.total,pair,countPairs,joint]
    | @insert j s hj ih =>
      rw [sum_insert hj,sum_insert hj,← ih]
      simpa using total_convex t K μ L (m j) (∑ i ∈ s, m i) 1 1
  exact he _

theorem sum_x {Y : Type} [Fintype Y] (f : Y ↪ X) (v : Wave X) (j : Y) :
    ∑ τ, (ev (slice f v τ) (pauliX j)).re = (ev v (pauliX (f j))).re := by
  have hv (b) : ev v (ladder (f j) b) = ∑ τ, ev (slice f v τ) (ladder j b) := by
    simpa [pureMoments,relabel] using pure_slice f v [(j,b)]
  simp only [pauliX,ev_add,hv,Complex.add_re,Complex.re_sum,sum_add_distrib]

theorem Floor.slice (hf : Floor t K μ h E L) (f : Site L ↪ X) (v : Wave X)
    (u : Site L → ℝ) (hu : ∑ i, u i = 0) :
    E * mass v + h * (∑ i, (ev v (pauliX (f i))).re) +
      h * (∑ i, u i * (ev v (pauliX (f i))).re) ≤
      total t K μ L (fun w => pureMoments v (relabel f w)) + 8*h*(∑ i, (u i)^2)*mass v := by
  have he : (fun w => pureMoments v (relabel f w)) = ∑ τ, pureMoments (XY.slice f v τ) := by
    ext w : 1
    rw [Finset.sum_apply,pure_slice]
  rw [he,sum_total]
  have hx := sum_le_sum (s := univ) (fun τ _ => hf u hu (XY.slice f v τ))
  simp only [sum_add_distrib,← mul_sum,mass_slice] at hx
  rw [sum_comm (f := fun τ i => (ev (XY.slice f v τ) (pauliX i)).re),
    sum_comm (f := fun τ i => u i * (ev (XY.slice f v τ) (pauliX i)).re)] at hx
  simp only [← mul_sum,sum_x] at hx
  simp only [total_pure]
  exact hx

theorem divergence (π : Equiv.Perm X) (a b : X → ℝ) :
    (∑ i, (a i - a (π.symm i))) = 0 ∧
    (∑ i, (a i - a (π.symm i))*b i) = ∑ i, a i*(b i-b (π i)) ∧
    (∑ i, (a i - a (π.symm i))^2) ≤ 4*∑ i, (a i)^2 := by
  refine ⟨by rw [sum_sub_distrib,Equiv.sum_comp π.symm,sub_self],?_,?_⟩
  · simp only [mul_sub,sub_mul,sum_sub_distrib]
    congr 1
    exact (Equiv.sum_comp π (fun i => a (π.symm i) * b i)).symm.trans (sum_congr rfl fun i _ => by rw [π.symm_apply_apply])
  · have he := sum_le_sum (s := univ) fun i _ =>
      (show (a i - a (π.symm i))^2 ≤ 2*(a i)^2 + 2*(a (π.symm i))^2 by
        nlinarith [sq_nonneg (a i+a (π.symm i))])
    rw [sum_add_distrib,← mul_sum,← mul_sum,Equiv.sum_comp π.symm (fun i => a i ^ 2)] at he
    exact he.trans_eq (by ring)

theorem Floor.gradient (hf : Floor t K μ h E L) (hh : 0 < h) (f : Site L ↪ X) (v : Wave X)
    (π : Equiv.Perm (Site L)) (a : Site L → ℝ) :
    E * mass v + h * (∑ i, (ev v (pauliX (f i))).re) +
      h * (∑ i, a i * ((ev v (pauliX (f i))).re - (ev v (pauliX (f (π i)))).re)) ≤
      total t K μ L (fun w => pureMoments v (relabel f w)) + 32*h*(∑ i, (a i)^2)*mass v := by
  obtain ⟨hz,he,hb⟩ := divergence π a (fun i => (ev v (pauliX (f i))).re)
  have ht := hf.slice f v (fun i => a i - a (π.symm i)) hz
  rw [he] at ht
  refine ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (mass_nonneg _)))
  linarith only [mul_le_mul_of_nonneg_left hb hh.le]


end XY.Square.Selection
