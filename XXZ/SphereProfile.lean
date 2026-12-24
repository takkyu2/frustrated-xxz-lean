module

public import XXZ.SphereMap

/-!
# Descent of all word moments to the sphere including the poles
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

theorem spin_cont (ω : State) (w : Word Cell) :
    Continuous (fun p : Angles => spin (ca p) (cb p) ω w) := by
  have ha : Continuous ca := by unfold ca; fun_prop
  have hb : Continuous cb := by unfold cb; fun_prop
  induction w generalizing ω with
  | nil => exact continuous_const
  | cons g w ih =>
    obtain ⟨x,i⟩ := g
    simp only [spin]
    exact Continuous.add (Continuous.sub
      (((Complex.continuous_ofReal.comp ha).pow 2).mul (ih _))
      (((Complex.continuous_ofReal.comp hb).pow 2).mul (ih _)))
      (((Complex.continuous_ofReal.comp ha).mul (Complex.continuous_ofReal.comp hb)).mul
        ((ih ω).sub ((ih _).const_mul _)))

theorem globe_cont (η : State) : Continuous (globe η) := by
  refine continuous_pi fun w => ?_
  have hh : Continuous (fun p : Angles => wordPhase (fun _ : Cell => (p.2:ℂ)) w) := by
    induction w with
    | nil => exact continuous_const
    | cons g w ih =>
      obtain ⟨x,i⟩ := g
      change Continuous (fun p : Angles =>
        (if i then conj (p.2:ℂ) else (p.2:ℂ)) * wordPhase (fun _ : Cell => (p.2:ℂ)) w)
      exact Continuous.mul (by cases i <;> simp <;> fun_prop) ih
  exact hh.mul ((spin_cont (gauge η) w).const_mul (wordPhase signAt w))

def radius (t : ℝ) := M t (2*t) (2*(2*t))/2

theorem Top.base (ht : 0 < t) (he : Top t η) : sx η 0 = radius t ∧ sy η 0 = 0 ∧ sz η 0 = 0 := by
  have hv := Upper.max_value (show η ∈ Upper.top t (2*t) (2*(2*t)) from he)
  change amplitude η = (radius t:ℂ) at hv
  refine ⟨?_,?_,?_⟩
  · exact (congrArg Complex.re hv).trans (Complex.ofReal_re _)
  · exact (congrArg Complex.im hv).trans (Complex.ofReal_im _)
  have hρ : (corr η 0 0).re = 1/2 := Instrument.half_rho ht (by positivity) he.1
  rw [sz,hρ,sub_self,mul_zero]

theorem globe_moments (ht : 0 < t) (he : Top t η) (p : Angles) :
    amplitude (globe η p) = (radius t : ℂ) * (orient p).val.1 ∧
    sz (globe η p) 0 = radius t * (orient p).val.2 := by
  have hs := angle_unit p
  have hw := he.1.1.1
  obtain ⟨hx,hy,hz⟩ := he.base ht
  have hh : amplitude (meridian (ca p) (cb p) η) = ((cosine (ca p) (cb p) * radius t : ℝ) : ℂ) := by
    apply Complex.ext
    · change sx _ 0 = _
      rw [meridian_x hw,hx,hz,mul_zero,sub_zero,Complex.ofReal_re]
    change sy _ 0 = _
    rw [meridian_y hs hw,hy,Complex.ofReal_im]
  rw [globe,ray,phase_amplitude,hh,phase_z (Circle.norm_coe _),meridian_z hs hw,hx,hz,
    mul_zero,add_zero]
  simp only [orient,Complex.ofReal_mul]
  constructor <;> ring

theorem same_angles (ht : 0 < t) (he : Top t η) (p q : Angles)
    (h : orient p = orient q) : globe η p = globe η q := by
  have hu (p : Angles) : Point t 1 (globe η p) := by
    rw [orbit_eq ht (by decide : Even (1+3)) he,← globe_range]
    exact Set.mem_range_self _
  obtain ⟨hp,hp'⟩ := globe_moments ht he p
  obtain ⟨hq,hq'⟩ := globe_moments ht he q
  rw [h] at hp hp'
  exact unique_vector ht (by decide) he (hu q) (hu p) (hp.trans hq.symm) (hp'.trans hq'.symm)

theorem descent (ht : 0 < t) (he : Top t η) :
    ∃ F : Direction → State, Continuous F ∧ Set.range F = spinOrbit η ∧
      ∀ u, amplitude (F u) = (radius t : ℂ)*u.val.1 ∧ sz (F u) 0 = radius t * u.val.2 := by
  choose p hp using all_angles
  let F := fun u => globe η (p u)
  have hh : F ∘ orient = globe η := funext (fun q => same_angles ht he _ q (hp _))
  refine ⟨F,orient_quotient.continuous_iff.mpr (hh.symm ▸ globe_cont η),?_,?_⟩
  · rw [← globe_range,← hh,Set.range_comp,Set.range_eq_univ.mpr all_angles,Set.image_univ]
  intro u
  simpa only [hp] using globe_moments ht he (p u)

end Neel

end XY.Square
