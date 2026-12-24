module

public import XXZ.SpectrumPrices
public import XXZ.SpectrumPlaneXFit
public import XXZ.SpectrumPlaneZFit
public import XXZ.SpectrumAxisXFit
public import XXZ.SpectrumAxisZFit

/-!
# Eliminating the two unknown cosine moments by positivity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

variable {P Q : Trial} {f g : ℝ} {k : Bool}

theorem positive_double (h : Selected t K ω) (ht : 0 < t) (q : Bool) :
    0 ≤ double (kernel q ω) := by
  refine h.closed (P:=fun η => 0 ≤ double (kernel q η))
    (isClosed_le continuous_const (double_cont.comp (kernel_cont q))) ?_
  intro L ψ m hl hg _
  have he := double_eq hl ht hg q 0
  linarith only [he,mass_nonneg (arms (axis q) 0 *ᵥ ψ)]

def adjust (P : Trial) (r : ℝ) : Trial :=
  ⟨r^2*P.penalty,P.α,P.u,P.c,fun x => r*P.y x,r*P.m,r*P.n⟩

theorem adjust_fit (h : Fits P q k j) (hr : 0 < r) :
    Fits (adjust P r) q k j := by
  refine ⟨mul_pos (sq_pos_of_pos hr) h.pos,?_,avg_times r h.zeroth,?_⟩
  · intro x hx hy
    simp only [adjust,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.bound x hx hy) (sq_nonneg r)
  simpa only [adjust,mul_assoc] using avg_times r h.first

def linear (P Q : Trial) (d x z a b f g : ℝ) :=
  4*((x+d*z)*a+(z+d*x)*b+2*x*f+2*x*g) -
    2*d*x*P.penalty - 2*z*Q.penalty + x*P.u + z*Q.u - (P.α+Q.α)/4

theorem remove (h : Selected t K ω) (ht : 0 < t) (hd : 0 ≤ d)
    (hx : 0 ≤ Cx ω) (hz : 0 ≤ Cz ω)
    (hP : 4*P.penalty+8*Q.penalty ≤ P.c) (hQ : 4*d^2*P.penalty ≤ Q.c)
    (ha : a ≤ P.m) (hb : b ≤ P.n) (hf : f ≤ Q.m) (hg : g ≤ Q.n) :
    linear P Q d (Cx ω) (Cz ω) a b f g ≤ net P Q d ω := by
  simp only [linear,net,valueAt,merit,base,tilt,rate,bond,Bool.false_eq_true,ite_true,ite_false]
  linarith only [mul_le_mul_of_nonneg_right hP (positive_double h ht false),
    mul_le_mul_of_nonneg_right hQ (positive_double h ht true),
    mul_le_mul_of_nonneg_left ha (show 0 ≤ Cx ω+d*Cz ω by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ Cz ω+d*Cx ω by positivity),
    mul_le_mul_of_nonneg_left hf hx,mul_le_mul_of_nonneg_left hg hx]

end XY.Square.Momentum.Spectrum
