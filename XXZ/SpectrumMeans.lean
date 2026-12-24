module

public import XXZ.SpectrumLists

/-!
# Exact zero and first moments of a signed pair of integer rows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

def side (b : Bool) (x : ℝ) := if b then max 0 (-x) else max 0 x

def measure (n : ℕ) : Row → ℝ
  | [] => 0
  | a::p => a*(wallis n^2/2) + measure (n+1) p

theorem avg_sum {f g : ℝ → ℝ} (hf : Tendsto (fun L => avg L f) atTop (𝓝 a))
    (hg : Tendsto (fun L => avg L g) atTop (𝓝 b)) :
    Tendsto (fun L => avg L (fun x => f x + g x)) atTop (𝓝 (a+b)) := by
  simpa only [avg,sum_add_distrib,add_div] using hf.add hg

theorem avg_times {f : ℝ → ℝ} (a : ℝ) (hf : Tendsto (fun L => avg L f) atTop (𝓝 b)) :
    Tendsto (fun L => avg L (fun x => a*f x)) atTop (𝓝 (a*b)) := by
  simpa only [avg,← mul_sum,mul_div_assoc] using hf.const_mul a

theorem avg_const (a : ℝ) : Tendsto (fun L => avg L (fun _ => a)) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun L => ?_)
  have h := volume_pos L
  simp only [avg,sum_const,nsmul_eq_mul,card_univ]
  exact (mul_div_cancel_left₀ a h.ne').symm

theorem side_limit (b : Bool) (n : ℕ) :
    Tendsto (fun L => avg L (fun x => side b x ^ (n+1))) atTop (𝓝 (wallis (n+1)^2/2)) := by
  cases b
  · exact pos_moment n
  exact below_limit n

theorem powers (b : Bool) (p : Row) (n : ℕ) :
    Tendsto (fun L => avg L (fun x => side b x ^ (n+1) * evaluate (side b x) p))
      atTop (𝓝 (measure (n+1) p)) := by
  induction p generalizing n with
  | nil => simpa only [measure,evaluate,mul_zero] using avg_const 0
  | cons a p ih =>
    have he (x : ℝ) : side b x^(n+1) * evaluate (side b x) (a::p) =
      a * side b x^(n+1) + side b x^(n+1+1)*evaluate (side b x) p := by
      rw [evaluate,pow_succ (side b x) (n+1)]
      ring
    simp only [he,measure]
    exact avg_sum (avg_times _ (side_limit b n)) (ih _)

def joined (c : ℤ) (p q : Row) (x : ℝ) :=
  (c + side false x * evaluate (side false x) p + side true x * evaluate (side true x) q) /
    100000000

theorem joined_zero (c : ℤ) (p q : Row) :
    Tendsto (fun L => avg L (joined c p q)) atTop
      (𝓝 (((c:ℝ)+measure 1 p+measure 1 q)/100000000)) := by
  have he := (avg_sum (avg_sum (avg_const c) (powers false p 0)) (powers true q 0)).div_const
    100000000
  simpa only [joined,avg,zero_add,pow_one,← sum_div,div_right_comm _ (100000000:ℝ)] using he

theorem joined_one (c : ℤ) (p q : Row) :
    Tendsto (fun L => avg L (fun x => joined c p q x*x)) atTop
      (𝓝 ((measure 2 p-measure 2 q)/100000000)) := by
  have hz : Tendsto (fun L => avg L (fun x => x)) atTop (𝓝 0) := by
    have he := avg_sum (side_limit false 0) (avg_times (-1) (side_limit true 0))
    have hh (x : ℝ) : side false x + -side true x = x := by
      simp [side]
      grind
    simpa only [zero_add,pow_one,hh,neg_one_mul,add_neg_cancel] using he
  have hw := (avg_sum (avg_sum (avg_times (c:ℝ) hz) (powers false p 1))
    (avg_times (-1) (powers true q 1))).div_const 100000000
  have ht (x : ℝ) : joined c p q x*x =
      (c*x + side false x^2*evaluate (side false x) p +
       -1*(side true x^2*evaluate (side true x) q))/100000000 := by
    rcases le_total x 0 with h|h
    · simp only [joined,side,Bool.false_eq_true,ite_false,ite_true,max_eq_left h,
        max_eq_right (neg_nonneg.mpr h)]
      ring
    simp only [joined,side,Bool.false_eq_true,ite_false,ite_true,max_eq_right h,
      max_eq_left (neg_nonpos.mpr h)]
    ring
  simp only [ht,avg,← sum_div,div_right_comm _ (100000000:ℝ)]
  simpa only [avg,mul_zero,zero_add,neg_one_mul,sub_eq_add_neg] using hw

end XY.Square.Momentum.Spectrum
