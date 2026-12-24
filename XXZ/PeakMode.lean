module

public import XXZ.BinPoly
public import XXZ.Averages

/-!
# Controlling each fixed spatial window close to the Bragg mode
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

variable {L : ℕ} {x y z a b s t K : ℝ} {j k n : ℕ}
variable {F : Finset Cell} {u v : Cell} {p : Site L}

def test (F : Finset Cell) (p : Site L) :=
  Gram.square (fun x => (tone p (project L x)).re) F

theorem test_nonneg (F : Finset Cell) (p : Site L) : 0 ≤ test F p := by
  apply div_nonneg _ (sq_nonneg _)
  let t (i : F) := tone p (project L i)
  have hh : 0 ≤ (conj (∑ i, t i) * ∑ i, t i).re := by
    rw [Complex.conj_mul']
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
    exact sq_nonneg _
  have he (i j : F) : tone p (project L (j.val-i.val)) = conj (t i) * t j := by
    rw [show project L (j.val-i.val) = project L j.val - project L i.val by simp [project],
      tone_sub,mul_comm]
  simp only [map_sum,sum_mul,mul_sum,Complex.re_sum] at hh
  rw [sum_comm] at hh
  simpa only [Gram.cross,he] using hh

theorem tone_sq (p u : Site L) : ‖tone p u - 1‖ ^ 2 = 2*(1-(tone p u).re) := by
  have hu := congrArg Complex.re (Complex.conj_mul' (tone p u - 1))
  rw [← Complex.ofReal_pow,Complex.ofReal_re,map_sub,map_one,sub_mul,mul_sub,tone_conj,
    one_mul,mul_one,Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.conj_re,Complex.one_re] at hu
  linarith

theorem gamma_hi (p : Site L) : gamma p ≤ 1 := by
  have hl (a : Bool) : cosP p a ≤ 1 := by rw [cosP_eq]; apply cos_le_one
  unfold gamma
  linarith [hl true,hl false]

def Controlled (x : Cell) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} (p : Site L), ‖tone p (project L x) - 1‖ ^ 2 ≤ C * (1-gamma p)

theorem Controlled.add (hu : Controlled u) (hv : Controlled v) : Controlled (u+v) := by
  obtain ⟨c,hc,h⟩ := hu
  obtain ⟨d,hd,k⟩ := hv
  refine ⟨2*(c+d),by positivity,fun {L} p => ?_⟩
  let x := tone p (project L u)
  let y := tone p (project L v)
  rw [show project L (u+v) = project L u + project L v by simp [project],tone_add]
  change ‖x*y-1‖^2 ≤ _
  have he : ‖x*y-1‖ ≤ ‖y-1‖+‖x-1‖ := by
    rw [show x*y-1 = x*(y-1)+(x-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,show ‖x‖=1 from norm_tone _ _,one_mul]
  have hf : ‖x*y-1‖^2 ≤ (‖y-1‖+‖x-1‖)^2 := by gcongr
  dsimp only [x,y] at hf
  dsimp only [x,y]
  linarith only [hf,sq_nonneg (‖tone p (project L v)-1‖ - ‖tone p (project L u)-1‖),h p,k p]

theorem Controlled.neg (hu : Controlled u) : Controlled (-u) := by
  obtain ⟨c,hc,h⟩ := hu
  refine ⟨c,hc,fun {L} p => ?_⟩
  rw [show project L (-u) = -project L u by simp [project],tone_sq,tone_neg,Complex.conj_re,
    ← tone_sq]
  exact h p

theorem controlled (x : Cell) : Controlled x := by
  have ha (a) : Controlled (step a) := by
    refine ⟨4,by norm_num,fun {L} p => ?_⟩
    rw [tone_sq]
    have he (b) : cosP p b ≤ 1 := by rw [cosP_eq]; exact cos_le_one _
    change 2*(1-cosP p a) ≤ _
    cases a <;> unfold gamma <;> linarith [he true,he false]
  have hh (a y) : Controlled (y+step a) = Controlled y := by
    apply propext
    exact ⟨fun h => by simpa using h.add (ha a).neg,fun h => h.add (ha a)⟩
  rw [constant_of_steps Controlled hh]
  exact ⟨0,le_rfl,fun {L} p => by rw [show project L 0 = 0 by ext <;> simp [project],tone_zero]; simp⟩

theorem window_control (hF : F.Nonempty) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L : ℕ} (p : Site L), 1-test F p ≤ C * (1-gamma p) := by
  choose c hc he using controlled
  refine ⟨(∑ i : F, ∑ j : F, c (j.val-i.val)/2)/(F.card:ℝ)^2,
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      exact div_nonneg (hc _) (by norm_num)) (sq_nonneg _),fun {L} p => ?_⟩
  have hp : 0 < (F.card:ℝ)^2 := by have := card_pos.mpr hF; positivity
  rw [test,Gram.square,Gram.cross,div_mul_eq_mul_div]
  have hr (i j : F) : 1 - (tone p (project L (j.val - i.val))).re ≤
      c (j.val-i.val) / 2 * (1 - gamma p) := by
    have hb := he (j.val-i.val) p
    rw [tone_sq] at hb
    linarith
  have hh := sum_le_sum (s := (univ : Finset F)) fun i _ =>
    sum_le_sum (s := (univ : Finset F)) fun j _ => hr i j
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
    ← sum_mul] at hh
  field_simp
  linarith

end Momentum

end XY.Square
