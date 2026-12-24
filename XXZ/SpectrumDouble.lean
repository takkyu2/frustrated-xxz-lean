module

public import XXZ.SpectrumStars

/-!
# The second cosine moment as a positive four-neighbour correlation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

def double (f : Cell → ℝ) := (∑ e : Ray, ∑ k : Ray, f (ray k - ray e)) / 16

theorem double_cont : Continuous double := by unfold double; fun_prop

theorem proj_sub (L : ℕ) (i j : Cell) : project L (i-j) = project L i - project L j := by
  rw [sub_eq_add_neg,sub_eq_add_neg,project_add,neg_proj]

theorem double_eq (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (q : Bool) (i : Site L) :
    mass (arms (axis q) i *ᵥ ψ) = 16 * double (kernel q (inBox L ψ)) := by
  have he (e k : Ray) :
      (ev ψ (axis q (starAt i e) * axis q (starAt i k))).re =
        kernel q (inBox L ψ) (ray k - ray e) := by
    rw [← read_axis hl (hg.invariant ht) hg.1 q (starAt i e)]
    congr 4
    simp only [starAt,proj_sub]
    abel
  rw [← Complex.ofReal_re (mass _),← ev_square]
  simp only [arms,conjTranspose_sum,adj,sum_mul,mul_sum,ev_sum,Complex.re_sum,he,double]
  rw [sum_comm]
  ring

theorem symbol (p : Site L) : ∑ e : Ray, tone p (project L (ray e)) = 4 * (gamma p:ℂ) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,ray,ite_true,Bool.false_eq_true,ite_false,
    neg_proj,tone_neg,gamma,cosP]
  apply Complex.ext <;> simp; ring

theorem two_symbol (p : Site L) :
    ∑ e : Ray, ∑ k : Ray, (tone p (project L (ray k - ray e))).re = 16 * gamma p ^ 2 := by
  simp only [proj_sub,tone_sub,← Complex.re_sum,← sum_mul,← mul_sum,← map_sum,symbol]
  simp
  ring

theorem second_moment {S : Site L → ℝ} {f : Cell → ℝ} (h : Profile S f A B) :
    ∑ p, gamma p ^ 2 * S p = volume L * double f := by
  have he : ∑ p, 16 * gamma p ^ 2 * S p = 16 * (volume L * double f) := by
    simp only [← two_symbol,sum_mul]
    rw [sum_comm]
    simp_rw [sum_comm (s:=univ (α:=Site L)) (t:=univ (α:=Ray))]
    simp only [h.words,← mul_sum,double]
    ring
  simp only [mul_assoc,← mul_sum] at he
  linarith only [he]

end XY.Square.Momentum.Spectrum
