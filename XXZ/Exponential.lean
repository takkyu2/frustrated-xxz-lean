module

public import XXZ.StepLimit

/-!
# Ground-vector exponential moment from summable transverse correlations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open NormedSpace

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {ψ : Wave X}
    {G : Op X} {D : I → Op X} {A : I → ℂ → Op X}
    {k : ℕ} {R B η r β : ℝ} {w : I → ℂ}

def GridBound (ψ : Wave X) (G : Op X) (D : I → Op X) (R : ℝ) :=
  ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ n : ℕ, ∃ b : Grid n I → Grid n I → ℝ,
    Control ψ (kernel G a) time (fun u => D u.2) b ∧
    ∀ v, a * ∑ u, b u v ≤ R

theorem time_limit (hb : 0 < β) :
    Tendsto (fun n : ℕ => β*Disk.dt n) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [mul_zero] using (tendsto_nhds_of_tendsto_nhdsWithin Disk.dt_pos).const_mul β
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change 0 < β * Disk.dt n
    unfold Disk.dt
    positivity

theorem exponential_moment (hp : Law ψ) (hr : Plain ψ) (ht : ∀ a : ℝ, 0 ≤ a → Flow ψ (kernel G a))
    (hc : ∀ i, Curve k B (A i) (D i)) (he : ∀ i, ev ψ (A i 1) = 0) (hb : 0 ≤ B)
    (hg : GridBound ψ G D R) (hR : 0 ≤ R) (hη : 0 < η) (hu : η ≤ 1)
    (hw : ∀ i, ‖w i‖ ≤ r) (hr' : 0 ≤ r) (hs : (factor k η / η)^2 * R * (2*η*B*r) ≤ 1/2)
    (hβ : 0 < β) :
    ‖ev ψ (exp ((β:ℂ) • ((∑ i, w i • A i 1) - G)))‖ ≤
      Real.exp (β * (2 * Fintype.card I * (2*η*B*r))) := by
  apply le_of_tendsto (cycle_norm ψ (fun i => w i • A i 1) G β)
  filter_upwards [(time_limit hβ).eventually hg,eventually_gt_atTop (0:ℕ)] with n hv hn
  let a := β * Disk.dt n
  have ha : 0 < a := by unfold a Disk.dt; positivity
  have hn' : (n:ℝ)*a = β := by unfold a Disk.dt; field_simp
  obtain ⟨b,hb',hz⟩ := hv n
  obtain ⟨U,hu',hx⟩ := stack (kernel G a) I n
  let z := fun i : Grid n I => (a:ℂ)*w i.2
  have hw' (i : Grid n I) : ‖z i‖ ≤ a*r := by
    rw [show z i = _ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (hw _) ha.le
  have hR' (v : Grid n I) : ∑ u, b u v ≤ R/a :=
    (le_div_iff₀' ha).mpr (hz _)
  have hs' : (factor k η / η)^2 * (R/a) * (2*η*B*(a*r)) ≤ 1/2 := by
    convert hs using 1
    field_simp
  have hq := hu'.sum_bound (ht a ha.le) (A := fun i => A i.2) (fun i => hc i.2)
    hp hb' hr hb (fun i => he i.2) hη hu hw' (by positivity) hR' (by positivity) hs'
  have hh : 2 * (Fintype.card (Grid n I):ℝ) * (2*η*B*(a*r)) =
      β * (2 * Fintype.card I * (2*η*B*r)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← hn']
    ring
  rw [hh] at hq
  change ‖ev ψ ((block (fun i => 1 + a • w i • A i 1) * kernel G a) ^ n)‖ ≤ _
  rw [← hx]
  simpa only [z,mul_smul,Complex.coe_smul] using hq

end XY.Square.Upper
