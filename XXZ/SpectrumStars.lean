module

public import XXZ.SpectrumSquare

/-!
# Static expectations of the four-arm observables
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

theorem skew_pair (hn : HasCount m ψ) (i j : Site L) :
    ev ψ ((Instrument.skewY i)ᴴ * Instrument.skewY j) =
    ev ψ ((spinX i)ᴴ * spinX j) := by
  rw [skew_adjoint,Instrument.x_adj]
  simp only [Instrument.skewY,spinX,neg_mul,ev_neg,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    ev_smul,ev_add,ev_sub,charged_pair hn]
  ring

theorem skew_arms (hn : HasCount m ψ) (i : Site L) :
    mass (arms Instrument.skewY i *ᵥ ψ) = mass (arms spinX i *ᵥ ψ) := by
  apply Complex.ofReal_injective
  simp only [← ev_square,arms,conjTranspose_sum,sum_mul,mul_sum,ev_sum,skew_pair hn]

theorem arm_prod {U : Site L → Op (Site L)} (hu : ∀ i, (U i)ᴴ = U i)
    (h : ∀ (a : Bool) (i : Site L), (ev ψ (U i * U (i+project L (step a)))).re = x)
    (i : Site L) : (ev ψ (U i * arms U i)).re = 4 * x := by
  have he (e : Ray) : (ev ψ (U i * U (starAt i e))).re = x := by
    rcases e with ⟨a,b⟩
    cases b
    · change (ev ψ (U i * U (i + project L (-step a)))).re = x
      rw [neg_proj,← sub_eq_add_neg]
      have hd := h a (i - project L (step a))
      rw [sub_add_cancel,← Complex.conj_re (ev _ _),← ev_adjoint,conjTranspose_mul,hu,hu] at hd
      exact hd
    exact h a i
  simp only [arms,mul_sum,ev_sum,Complex.re_sum,he]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  ring

theorem arms_x (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hn : HasCount m ψ) (i : Site L) :
    (ev ψ (spinX i * arms spinX i)).re = 4 * Cx (inBox L ψ) := by
  refine arm_prod Instrument.x_adj (fun a j => ?_) _
  exact (read_axis hl (hg.invariant ht) hg.1 false j (step a)).trans (x_step ht hg hn a)

theorem arms_z (ht : 0 < t) (hg : Ground t K (2*K) L ψ) (i : Site L) :
    (ev ψ (spinZ i * arms spinZ i)).re = 4 * (-Cz (inBox L ψ)) :=
  arm_prod spin_adjoint (vertical_coeff ht hg) i

theorem arm_color (hl : Even (L+3)) (i : Site L) (e : Ray) :
    color L (starAt i e) = -color L i := by
  rcases e with ⟨a,b⟩
  cases b
  · change color L (i + project L (-step a)) = _
    rw [neg_proj,← sub_eq_add_neg]
    have hd := color_step hl (i-project L (step a)) a
    rw [sub_add_cancel] at hd
    rw [hd,neg_neg]
  exact color_step hl i a

theorem colored (hl : Even (L+3)) (i : Site L) :
    mass (arms (axis true) i *ᵥ ψ) = mass (arms spinZ i *ᵥ ψ) := by
  simp only [arms,axis,ite_true,arm_color hl,← smul_sum,Matrix.smul_mulVec,mass_smul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,neg_sq,sq (color L i),color_unit,one_mul]

end XY.Square.Momentum.Spectrum
