module

public import XXZ.SpectrumDouble

/-!
# Coupled second-moment sum rules on the full ground space
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

def rate (q : Bool) (d : ℝ) (ω : State) :=
  if q then 8 * double (kernel false ω) + 2*Cz ω
  else 4 * (double (kernel false ω) + d^2 * double (kernel true ω)) + 2*d*Cx ω

theorem rate_cont (q : Bool) (d : ℝ) : Continuous fun η => rate q d η := by
  have hx := double_cont.comp (kernel_cont false)
  have hz := double_cont.comp (kernel_cont true)
  unfold Function.comp at hx hz
  cases q <;> simp only [rate,ite_true,Bool.false_eq_true,ite_false,Cx,Cz,G,corr,checker,
    checkerCorr,joint] <;> fun_prop

theorem rule (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hn : HasCount m ψ) (hi : ∀ i : Site L, Function.Injective (starAt i))
    (hd : K = 2*t*d) (q : Bool) :
    ∑ p, squareMode q (liftCost t K ψ) ψ p = volume L * ((2*t)^2 * rate q d (inBox L ψ)) := by
  have he (i : Site L) :
      second (axis q i) (liftCost t K ψ) ψ = (2*t)^2 * rate q d (inBox L ψ) := by
    have hx : mass (arms spinX i *ᵥ ψ) = 16 * double (kernel false (inBox L ψ)) :=
      double_eq hl ht hg false i
    have hz := double_eq hl ht hg true i
    rw [colored hl] at hz
    cases q
    · rw [torque_x hg i (hi i),skew_arms hn,hx,hz,arms_x hl ht hg hn,rate,hd]
      simp only [Bool.false_eq_true,ite_false]
      ring
    · rw [torque_z hg i (hi i),skew_arms hn,hx,arms_z ht hg,rate,ite_eq_left_iff.mpr (fun hh => (hh rfl).elim)]
      ring
  rw [square_total]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,volume]

theorem at_zero (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (q : Bool) : kernel q (inBox L ψ) 0 = 1/4 := by
  have hv : HalfSpin (axis q (0:Site L)) := by
    cases q
    · exact half_x _
    simp only [HalfSpin,axis,ite_true,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,color_unit,
      Complex.ofReal_one,one_smul]
    exact half_z _
  rw [← read_axis hl (hg.invariant ht) hg.1 q 0,project_zero,add_zero]
  nth_rw 1 [← adj q (0:Site L)]
  rw [ev_square,Complex.ofReal_re,hv.mass,hg.1]

theorem normalized (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hn : HasCount m ψ) (q : Bool) :
    near (kernel q (inBox L ψ)) = if q then Cz (inBox L ψ) else Cx (inBox L ψ) := by
  cases q <;> simp only [near,kernel,Bool.false_eq_true,ite_false,ite_true,x_step ht hg hn,
    z_step ht hg,add_self_div_two]

end XY.Square.Momentum.Spectrum
