module

public import J1J2.HarmonicTorus

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Harmonic

open Sharp Moment

variable {L : ℕ} {x y u v : ℝ} {d : Cell}

variable {f : Cell → ℝ} {C : ℝ}

theorem signal_read (d : Cell) (he : ∀ x, f (-x) = f x) (L : ℕ) :
    read (signal d) f L = mean (localAverage L f) d := by
  rw [read,div_eq_iff (volume_pos L).ne']
  simp only [signal_tone,mean,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,
    toneCos,fejer_words he]
  ring

theorem signal_limit (d : Cell) (he : ∀ x, f (-x) = f x) (hb : ∀ i, |f i| ≤ C) :
    Tendsto (read (signal d) f) atTop (𝓝 (mean f d)) := by
  have hh : Continuous (fun f => mean f d) := by unfold mean; fun_prop
  exact (hh.continuousAt.tendsto.comp (localAverage_limit hb)).congr
    (fun L => (signal_read d he L).symm)

theorem signal_lipschitz (d : Cell) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L} (p : Site L), |signal d (gamma p) (nu p)-1| ≤ C*(1-gamma p) := by
  choose c hc hh using controlled
  refine ⟨mean c d/2,?_,fun {L} p => ?_⟩
  · unfold mean
    exact div_nonneg (div_nonneg (add_nonneg (add_nonneg (add_nonneg (hc _) (hc _))
      (hc _)) (hc _)) (by norm_num)) (by norm_num)
  rw [abs_of_nonpos (sub_nonpos.mpr (le_trans (le_abs_self _) (signal_bound d p)))]
  have ha (x : Cell) : 2*(1-toneCos p x) ≤ c x*(1-gamma p) := by
    rw [toneCos,← Momentum.tone_sq]
    exact hh x p
  rw [signal_tone,mean,mean]
  linarith only [ha d,ha (d.1,-d.2),ha (d.2,d.1),ha (d.2,-d.1)]

variable {I : Type} [Fintype I]

def packet (loc : I → Cell) (w : I → ℝ) (x y : ℝ) := ∑ i, w i * signal (loc i) x y

theorem packet_limit (loc : I → Cell) (w : I → ℝ)
    (he : ∀ x, f (-x) = f x) (hb : ∀ i, |f i| ≤ C) :
    Tendsto (read (packet loc w) f) atTop (𝓝 (∑ i, w i * mean f (loc i))) := by
  have ht := tendsto_finsetSum (s:=univ) (fun i _ => (signal_limit (loc i) he hb).const_mul (w i))
  apply ht.congr
  intro L
  simp only [read,packet,Finset.sum_mul,← mul_div_assoc,← sum_div,mul_sum,mul_assoc]
  exact congrArg (· / volume L) sum_comm

theorem packet_contact (loc : I → Cell) (w : I → ℝ) (hw : 0 ≤ ∑ i, w i) :
    ∃ A, Contact (packet loc w) (∑ i, w i) A := by
  choose c hc hh using signal_lipschitz
  refine ⟨∑ i, |w i| * c (loc i), hw,
    sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (hc _)),fun {L} p => ?_⟩
  rw [packet,Finset.sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (hh (loc i) p) (abs_nonneg (w i))
  rw [← abs_mul,← mul_assoc] at h
  linarith only [(le_abs_self _).trans h]

end TorusFee.Harmonic
end FrustratedXXZ
