module

public import XXZ.SphereOrbit

/-!
# Continuous quotient from two rotation circles to the Néel sphere
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Neel

open CellOrder Finset Matrix

variable {L : ℕ} {t K μ a b c d : ℝ} {ω η ξ : State} {x y : Cell}
  {w v : Word Cell} {z : ℂ}

abbrev Angles := Circle × Circle

def ca (p : Angles) := (p.1 : ℂ).re
def cb (p : Angles) := (p.1 : ℂ).im

theorem circle_sq (u : Circle) : (u:ℂ).re^2 + (u:ℂ).im^2 = 1 := by
  have he := Complex.sq_norm (u:ℂ)
  rw [Circle.norm_coe,Complex.normSq_apply] at he
  linarith

theorem angle_unit (p : Angles) : ca p ^ 2 + cb p ^ 2 = 1 := circle_sq _

def orient (p : Angles) : Direction :=
  ⟨((p.2 : ℂ) * cosine (ca p) (cb p),sine (ca p) (cb p)), by
    simp only [norm_mul,Circle.norm_coe,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact turn_unit_circle (angle_unit p)⟩

theorem make_circle (hs : a^2+b^2=1) : ∃ p : Circle, (p:ℂ).re = a ∧ (p:ℂ).im = b := by
  let z : ℂ := ⟨a,b⟩
  have hz : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    change a*a+b*b=1^2
    linarith
  exact ⟨⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; simpa using hz⟩,rfl,rfl⟩

theorem phase_circle (z : ℂ) : ∃ u : Circle, (u:ℂ) * ‖z‖ = z := by
  by_cases he : z = 0
  · exact ⟨1,by simp [he]⟩
  let w := z / (‖z‖:ℂ)
  have hw : ‖w‖ = 1 := by
    simp [w,div_self (norm_ne_zero_iff.mpr he)]
  refine ⟨⟨w,by change w ∈ Metric.sphere (0:ℂ) 1; simpa using hw⟩,?_⟩
  exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr he))

theorem all_angles : Function.Surjective orient := by
  rintro ⟨⟨z,r⟩,h⟩
  obtain ⟨a,b,hs,hc,hd⟩ := choose_angle (c := ‖z‖) (d := r) h
  obtain ⟨p,hp,hp'⟩ := make_circle hs
  obtain ⟨u,hu⟩ := phase_circle z
  refine ⟨(p,u),Subtype.ext (Prod.ext ?_ ?_)⟩
  · change (u:ℂ) * ↑(cosine (p:ℂ).re (p:ℂ).im) = z
    rw [hp,hp',hc,hu]
  change sine (p:ℂ).re (p:ℂ).im = r
  rw [hp,hp',hd]

theorem orient_cont : Continuous orient := by
  apply Continuous.subtype_mk
  unfold ca cb cosine sine
  fun_prop

theorem compact_direction : CompactSpace Direction := by
  apply isCompact_univ_iff.mp
  rw [← Set.range_eq_univ.mpr all_angles]
  exact isCompact_range orient_cont

theorem orient_quotient : IsQuotientMap orient :=
  IsQuotientMap.of_surjective_continuous all_angles orient_cont

def globe (η : State) (p : Angles) := ray η (ca p) (cb p) p.2

theorem globe_range (η : State) : Set.range (globe η) = spinOrbit η := by
  ext ω
  rw [mem_orbit]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨ca p,cb p,p.2,angle_unit p,Circle.norm_coe _,rfl⟩
  rintro ⟨a,b,z,hs,hz,rfl⟩
  obtain ⟨p,rfl,rfl⟩ := make_circle hs
  exact ⟨(p,⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; simpa using hz⟩),rfl⟩

end Neel

end XY.Square
