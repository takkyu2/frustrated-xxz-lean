module

public import J1J2.WaveBudget

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {L n : ℕ} {t K g r A B : ℝ} {ω : State} {p : Site L}

def nu (p : Site L) := cosP p false * cosP p true

def reverseY (L : ℕ) : Equiv.Perm (Site L) where
  toFun p := (p.1,-p.2)
  invFun p := (p.1,-p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem nu_bounds (p : Site L) : 2*gamma p - 1 ≤ nu p ∧ nu p ≤ gamma p ^ 2 := by
  have hh (a : Bool) : 0 ≤ 1-cosP p a := sub_nonneg.mpr (by rw [cosP_eq]; exact Real.cos_le_one _)
  unfold nu gamma
  constructor
  · linarith only [mul_nonneg (hh false) (hh true)]
  · linarith only [sq_nonneg (cosP p false - cosP p true)]

theorem diag_cos (p : Site L) :
    toneCos p (diagStep false) + toneCos p (diagStep true) = 2*nu p := by
  rw [toneCos,toneCos,show diagStep false = step false + step true by rfl,
    show diagStep true = step false - step true by rfl,project_add,
    show project L (step false-step true) = project L (step false)-project L (step true) by
      simp [project],tone_add,tone_sub,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  unfold nu cosP
  ring

theorem sym_sum (L : ℕ) (R : Equiv.Perm (Site L)) (h : ∀ p, gamma (R p) = gamma p)
    (f : Bool → Site L → ℝ) (k : Site L → ℝ)
    (hf : ∀ p, f true (R p) = f false p) (hk : ∀ p, f false p + f true p = 2*k p)
    (w : ℝ → ℝ) (a : Bool) :
    ∑ p, f a p * w (gamma p) = ∑ p, k p * w (gamma p) := by
  have he := Equiv.sum_comp R (fun p => f true p * w (gamma p))
  simp only [hf,h] at he
  have hi : ∑ p, f false p * w (gamma p) + ∑ p, f true p * w (gamma p) =
      2 * ∑ p, k p * w (gamma p) := by
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun p _ => by rw [← add_mul,hk,mul_assoc]
  cases a <;> linarith only [hi,he]

theorem step_sum (L : ℕ) (w : ℝ → ℝ) (a : Bool) :
    ∑ p : Site L, toneCos p (step a) * w (gamma p) = ∑ p : Site L, gamma p * w (gamma p) := by
  refine sym_sum L (Equiv.prodComm _ _) ?_ (fun b p => cosP p b) gamma ?_ ?_ w a
  · intro p
    simp [gamma,cosP,tone_axis,component,add_comm]
  · intro p
    simp [cosP,tone_axis,component]
  · intro p
    unfold gamma
    ring

theorem diag_sum (L : ℕ) (w : ℝ → ℝ) (a : Bool) :
    ∑ p : Site L, toneCos p (diagStep a) * w (gamma p) = ∑ p : Site L, nu p * w (gamma p) := by
  refine sym_sum L (reverseY L) ?_ (fun b p => toneCos p (diagStep b)) nu ?_ diag_cos w a
  · intro p
    have ha : tone (reverseY L p) (project L (step false)) = tone p (project L (step false)) := by
      simp [tone_axis,component,reverseY]
    have hb : tone (reverseY L p) (project L (step true)) =
        conj (tone p (project L (step true))) := by
      rw [← neg_tone]
      simp [tone_axis,component,reverseY]
    rw [gamma,gamma,cosP,cosP,ha,hb,Complex.conj_re]
    rfl
  · intro p
    simp [toneCos,tone,project,diagStep,step,reverseY]

def axialMean (f : Cell → ℝ) (d : Bool → Cell) := (f (d false) + f (d true))/2

def shell (ω : State) (t K : ℝ) (d : Bool → Cell) (x : ℝ) :=
  axialMean (baseCost ω t K) d + axialMean (waveCost ω t K) d * x

theorem band_sum (L : ℕ) (ω t K d) (k : Site L → ℝ) (w : ℝ → ℝ)
    (h : ∀ a, ∑ p : Site L, toneCos p (d a) * w (gamma p) = ∑ p, k p * w (gamma p)) :
    ∑ p : Site L, band ω t K d p * w (gamma p) = ∑ p, 4*shell ω t K d (k p) * w (gamma p) := by
  simp only [band,Fintype.sum_bool,shell,axialMean,add_mul,mul_add]
  simp only [sum_add_distrib]
  simp only [mul_assoc,← mul_sum,h]
  ring

end FrustratedXXZ
