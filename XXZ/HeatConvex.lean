module

public import XXZ.HeatLimit
public import XXZ.Half

/-!
# Grand-canonical Gibbs expectations are supporting slopes of thermal pressure
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Heat

open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {t K μ β r h : ℝ} {L M N : ℕ}
  {X Y I : Type} [Fintype X] [Fintype Y] {A B H : Op X}

theorem support (ha : A.IsHermitian) (hb : B.IsHermitian) (β : ℝ) :
    Real.log (Z β A) +
      β * ∑ i, weight ha.eigenvalues β i * (ha.eigenvalues i - (ev (mode ha i) B).re)
      ≤ Real.log (Z β B) := by
  let w := weight ha.eigenvalues β
  let y := fun i => (ev (mode ha i) B).re
  have hz := Z_pos ha β
  have he := convexOn_exp.map_sum_le (t := univ)
    (w := w) (p := fun i => β*(ha.eigenvalues i-y i))
    (fun i _ => (weight_pos _ _ _).le) (weight_sum _ _) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at he
  have hu : ∑ i, w i * Real.exp (β*(ha.eigenvalues i-y i)) ≤ Z β B / Z β A := by
    rw [Z_eq ha,Z,← sum_energy ha,sum_div]
    refine sum_le_sum fun i _ => ?_
    unfold w weight
    rw [div_mul_eq_mul_div,
      ← Real.exp_add,show -β * ha.eigenvalues i + β*(ha.eigenvalues i-y i) = -β*y i by ring]
    exact div_le_div_of_nonneg_right (peierls hb β (mode_unit ha i)) (partition_pos _ _).le
  have ht := Real.log_le_log (Real.exp_pos _) (he.trans hu)
  rw [Real.log_exp,Real.log_div (Z_pos hb β).ne' hz.ne'] at ht
  rw [add_comm,← le_sub_iff_add_le,mul_sum]
  simpa only [w,y,mul_left_comm β] using ht

theorem finite_support (t K μ ν : ℝ) (hβ : 0 < β) (L : ℕ) :
    thermalPressure t K μ β L + (ν-μ) * rho (gibbs t K μ β L) ≤ thermalPressure t K ν β L := by
  let ω := gibbs t K μ β L
  have he : (ν-μ) * rho ω = densityEnergy t K μ ω - densityEnergy t K ν ω := by
    unfold densityEnergy; ring
  let f := eigenwave t K μ L
  let p := weight (level t K μ L) β
  have hm (x) : densityEnergy t K x ω =
      (∑ i, p i * energy t K x L (f i)) / volume L := by
    rw [show ω = _ from gibbs_mix t K μ β L,densityEnergy_mix]
    simp only [averaged_energy,← mul_div_assoc,← sum_div,p,f]
  have hh := support (hamiltonian_hermitian t K μ L) (hamiltonian_hermitian t K ν L) β
  have ht : Real.log (Z β (hamiltonian t K μ L)) + β * (∑ i,
      p i * (level t K μ L i - energy t K ν L (f i))) ≤ Real.log (Z β (hamiltonian t K ν L)) := hh
  change Real.log (Z β (hamiltonian t K μ L)) / (β * volume L) + (ν-μ)*rho ω ≤
    Real.log (Z β (hamiltonian t K ν L)) / (β * volume L)
  rw [he,hm,hm,← sub_div,← sum_sub_distrib]
  simp only [f,eigenwave_energy,← mul_sub]
  have hv := volume_pos L
  field_simp
  linarith

end Heat

end XY.Square
