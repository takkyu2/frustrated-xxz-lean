module

public import J1J2.HarmonicContact
public import J1J2.AntiSpectrum

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Harmonic

open Sharp Moment

variable {L : ℕ} {x y u v : ℝ} {d : Cell}

variable {I R : Type} [Fintype I] [Fintype R]

def panel (loc : I → Cell) (a b : R → I → ℝ) (x y : ℝ) :=
  ∑ r, ∑ i, ∑ j, a r i * b r j * signal (loc j-loc i) x y

theorem signal_neg (d : Cell) (x y : ℝ) : signal (-d) x y = signal d x y := by
  simp [signal,group,wave_neg]

theorem panel_comm (loc : I → Cell) (a b : R → I → ℝ) (x y : ℝ) :
    panel loc a b x y = panel loc b a x y := by
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← neg_sub (loc j) (loc i),signal_neg,mul_comm (a _ _)]

theorem panel_pos (loc : I → Cell) (a : R → I → ℝ) (p : Site L) :
    0 ≤ panel loc a a (gamma p) (nu p) := by
  refine sum_nonneg fun r _ => ?_
  let vert (i) : Cell := ((loc i).1,-(loc i).2)
  let exch (i) : Cell := ((loc i).2,(loc i).1)
  let diag (i) : Cell := ((loc i).2,-(loc i).1)
  have hp (f : I → Cell) : 0 ≤ Auxiliary.power f (a r) p := by
    rw [Auxiliary.power_eq]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he (i j) : mean (toneCos p) (loc j-loc i) =
      (toneCos p (loc j-loc i)+toneCos p (vert j-vert i)+toneCos p (exch j-exch i)+
        toneCos p (diag j-diag i))/4 := by
    simp only [mean,vert,exch,diag,Prod.fst_sub,Prod.snd_sub,Prod.mk_sub_mk,neg_sub_neg,neg_sub]
  have hb := add_nonneg (add_nonneg (add_nonneg (hp loc) (hp vert)) (hp exch)) (hp diag)
  simp only [signal_tone,he,← mul_div_assoc,mul_add,sum_add_distrib,← sum_div]
  exact div_nonneg hb (by norm_num)

theorem panel_form (loc : I → Cell) (a b : R → I → ℝ) (s t x y : ℝ) :
    panel loc (fun r i => s*a r i + t*b r i) (fun r i => s*a r i + t*b r i) x y =
      s^2*panel loc a a x y + 2*s*t*panel loc a b x y + t^2*panel loc b b x y := by
  rw [show 2*s*t*panel loc a b x y = s*t*panel loc a b x y + s*t*panel loc b a x y by
    rw [panel_comm loc b a]; ring]
  simp only [panel,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem discr {q c r : ℝ} (hc : 0 ≤ c)
    (h : ∀ s t : ℝ, 0 ≤ s^2*c + 2*s*t*q + t^2*r) : q^2 ≤ c*r := by
  rcases hc.eq_or_lt with e|e
  · subst c
    by_cases hh : q = 0
    · simp [hh]
    have ha := h ((-1-r)/(2*q)) 1
    have he : 2*((-1-r)/(2*q))*1*q = -1-r := by field_simp
    rw [he] at ha
    linarith only [ha]
  apply le_of_mul_le_mul_left _ e
  linarith only [h (-q) c]

theorem panel_det (loc : I → Cell) (a b : R → I → ℝ) (p : Site L) :
    panel loc a b (gamma p) (nu p)^2 ≤
      panel loc a a (gamma p) (nu p) * panel loc b b (gamma p) (nu p) := by
  apply discr (panel_pos loc a p)
  intro s t
  rw [← panel_form]
  exact panel_pos ..

def size (a : R → I → ℝ) : ℝ := ∑ r, ∑ i, ∑ j, |a r i * a r j|

theorem panel_bound (loc : I → Cell) (a : R → I → ℝ) (p : Site L) :
    panel loc a a (gamma p) (nu p) ≤ size a := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (signal_bound _ _))

theorem paired (loc : I → Cell) (a b : R → I → ℝ) :
    Pairing (panel loc a a) (panel loc b b) (panel loc a b) (max (size a) (size b)) where
  left p := ⟨panel_pos loc a p,(panel_bound loc a p).trans (le_max_left _ _)⟩
  right p := ⟨panel_pos loc b p,(panel_bound loc b p).trans (le_max_right _ _)⟩
  det p := panel_det loc a b p

end TorusFee.Harmonic
end FrustratedXXZ
