module

public import J1J2.Count

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix

variable {L : ℕ} {t K g : ℝ}

/-- Composite plaquette interaction combining both diagonal bonds with two copies of the axial bonds
to preserve reflection positivity. -/
def coupled (t K : ℝ) (ψ : Wave (Site L)) :=
  2 * Mirror.total (bare t K) ψ + diagonals (bare (-t) K ψ) false

theorem coupled_decreases (h : Even (L+3)) (a : Bool) (u : Site L)
    (ht : 0 ≤ t) (hk : 0 ≤ K) (ψ : Wave (Site L)) :
    change (line h a u) ψ (coupled t K) ≤ 0 := by
  let d := line h a u
  let r := Mirror.flip a u
  let A := changePair d (bare t K) ψ r
  let B := changePair d (bare (-t) K) ψ r
  let p := shift L a
  let q := shift L (!a)
  let C (x : Site L) := A x (x+p)
  have hv : ∑ x, (C x + C (x+q) + (B x (x+p+q) + B (x+q) (x+p))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro x _
    have hx : A x (x+p) + A (x+q) (x+p+q) + B x (x+p+q) + B (x+q) (x+p) ≤ 0 :=
      square_change h a u x ht hk ψ
    unfold C
    rw [add_right_comm x q p,← add_assoc]
    exact hx
  have he : ∑ x, C x = 2 * change d ψ (Mirror.total (bare t K)) :=
    sum_bare_change h a u t K ψ
  have hf : diagonals B a = 2 * change d ψ (fun φ => diagonals (bare (-t) K φ) false) :=
    sum_diagonal_change h a u _ (bare_comm _ _) ψ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    show (∑ x, C (x+q)) = ∑ x,C x from Equiv.sum_comp (Equiv.addRight q) C] at hv
  change (∑ x, C x) + (∑ x, C x) + diagonals B a ≤ 0 at hv
  rw [he,hf] at hv
  unfold change at hv
  change change d ψ _ ≤ _
  unfold change coupled
  linarith only [hv]

/-- A term lowering the sum of the two reflected energies may be included
without changing the Gaussian domination proof. -/
theorem with_extra (h : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    {F : Wave (Site L) → ℝ} (hF : Continuous F)
    (hf : ∀ a u ψ, mass ψ = 1 → change (line h a u) ψ F ≤ 0)
    {ψ : Wave (Site L)} (hm : mass ψ = 1) :
    ∃ φ : Wave (Site L), mass φ = 1 ∧
      (∀ a x, levy 1 t K φ x (x + shift L a) = 0) ∧
      Mirror.total (bare t K) φ + F φ + Mirror.total (fee t K) ψ ≤
        Mirror.total (bare t K) ψ + F ψ := by
  have hz : (1 : ℂ) * conj 1 = 1 := by simp
  obtain ⟨φ,hφ,hc,hb⟩ := best 1 t K L hF.neg
  simp only [Pi.neg_apply,sub_neg_eq_add] at hc hb
  have hx (a : Bool) (x : Site L) : levy 1 t K φ x (x + shift L a) = 0 := by
    apply cross_exact hz h ht hk a x φ hφ
    let u := x + shift L a
    let d := line h a u
    have h1 := (d.first_mass φ).trans hφ
    have h2 := (d.second_mass φ).trans hφ
    have hc1 := hc _ h1
    have hc2 := hc _ h2
    have he : F (d.first φ) + F (d.second φ) - 2 * F φ ≤ 0 := hf a u φ hφ
    obtain ⟨hm1,hm2⟩ := change_total hz h ht hk a u φ hφ
    change Mirror.total _ (d.first φ) + Mirror.total _ (d.second φ) ≤ _ at hm1 hm2
    have hb1 := hb _ h1 (by linarith only [hc1,hc2,hm1,he])
    have hb2 := hb _ h2 (by linarith only [hc1,hc2,hm1,he])
    exact le_antisymm hm2 (by linarith only [hb1,hb2,he])
  have ha : Mirror.total (cost 1 t K) φ = Mirror.total (bare t K) φ := by
    unfold shift at hx
    simp only [Mirror.total,cost,hx,sub_zero]
  have he : Mirror.total (cost 1 t K) ψ =
      Mirror.total (bare t K) ψ - Mirror.total (fee t K) ψ := by
    simp only [Mirror.total,cost,levy,Mirror.phase,fee,px,one_mul,Finset.sum_sub_distrib]
  refine ⟨φ,hφ,hx,?_⟩
  specialize hc ψ hm
  rw [ha,he] at hc
  linarith only [hc]

def finiteEnergy (t K g : ℝ) (ψ : Wave (Site L)) :=
  Mirror.total (bare t K) ψ + g * diagonals (bare (-t) K ψ) false

theorem split_energy (t K g : ℝ) (ψ : Wave (Site L)) :
    Mirror.total (bare ((1-2*g)*t) ((1-2*g)*K)) ψ + g * coupled t K ψ =
      finiteEnergy t K g ψ := by
  have hb (x y : Site L) :
      bare ((1-2*g)*t) ((1-2*g)*K) ψ x y = (1-2*g)*bare t K ψ x y := by
    unfold bare
    ring
  simp only [finiteEnergy,coupled,Mirror.total,hb,← Finset.mul_sum]
  ring

/-- Zero-temperature Gaussian domination holds on the full spin space for 0 ≤ g ≤ 1/2,
where the residual weight 1 − 2g bounds both transverse and longitudinal sources. -/
theorem gaussian (h : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (hu : g ≤ 1/2) {ψ : Wave (Site L)} (hm : mass ψ = 1) :
    ∃ φ : Wave (Site L), mass φ = 1 ∧
      finiteEnergy t K g φ + Mirror.total (fee ((1-2*g)*t) ((1-2*g)*K)) ψ ≤
        finiteEnergy t K g ψ := by
  have hc : 0 ≤ 1-2*g := by linarith
  have hf : Continuous (fun φ : Wave (Site L) => g * coupled t K φ) := by
    have hv := @continuous_ev (Site L) inferInstance
    unfold coupled diagonals Mirror.total bare
    fun_prop
  have hd (a u φ) : change (line h a u) φ (fun w => g * coupled t K w) ≤ 0 := by
    have ha := mul_nonpos_of_nonneg_of_nonpos hg (coupled_decreases h a u ht hk φ)
    unfold change at *
    linarith only [ha]
  obtain ⟨φ,hφ,_,he⟩ := with_extra h (mul_nonneg hc ht) (mul_nonneg hc hk) hf (fun a u φ _ => hd a u φ) hm
  rw [split_energy,split_energy] at he
  exact ⟨φ,hφ,he⟩

end FrustratedXXZ
