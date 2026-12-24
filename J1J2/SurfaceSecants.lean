module

public import J1J2.SurfacePrice

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace Surface

variable {L : ℕ} {t K g : ℝ} {ω : State} {ψ : Wave (Site L)}

open FiniteSweep

def loss (L : ℕ) (g d K : ℝ) :=
  (3+|K|)*(4+8*|g|)/(((L:ℝ)+3)*d)

variable {d : ℝ}

/-- Read the thermodynamic left derivative from finite slopes, up to
a uniform surface error divided by the anisotropy increment. -/
theorem left (L : ℕ) (g : ℝ) (hd : 0 < d) :
    leftRate g - loss L g d (1-d) ≤ slope (FiniteSweep.level L g) (1-d) 1 := by
  obtain ⟨p,_,hp,_,hl,_,_⟩ := rate_range g
  have hs := support_line hp (1-d)
  rw [← hl] at hs
  have h₁ := (abs_le.mp (uniform 1 g L)).1
  have h₂ := (abs_le.mp (uniform (1-d) g L)).2
  rw [abs_one] at h₁
  rw [slope_def_field,sub_sub_cancel,le_div_iff₀ hd,sub_mul,loss,
    ← div_div,div_mul_cancel₀ _ hd.ne']
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂,hs]

theorem right (L : ℕ) (g : ℝ) (hd : 0 < d) :
    slope (FiniteSweep.level L g) 1 (1+d) ≤ rightRate g + loss L g d (1+d) := by
  obtain ⟨_,p,_,hp,_,hr,_⟩ := rate_range g
  have hs := support_line hp (1+d)
  rw [← hr] at hs
  have h₁ := (abs_le.mp (uniform 1 g L)).1
  have h₂ := (abs_le.mp (uniform (1+d) g L)).2
  rw [abs_one] at h₁
  rw [slope_def_field,add_sub_cancel_left,div_le_iff₀ hd,add_mul,loss,
    ← div_div,div_mul_cancel₀ _ hd.ne']
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂,hs]

theorem left_support (he : Even (L+3)) (hd : 0 < d)
    (hp : TorusGround (1/2) (1-d) g ψ) :
    slope (FiniteSweep.level L g) (1-d) 1 ≤ zRate g (averaged L ψ) := by
  rw [slope_def_field,sub_sub_cancel,div_le_iff₀ hd]
  linarith only [support he hp 1]

theorem right_support (he : Even (L+3)) (hd : 0 < d)
    (hp : TorusGround (1/2) (1+d) g ψ) :
    zRate g (averaged L ψ) ≤ slope (FiniteSweep.level L g) 1 (1+d) := by
  rw [slope_def_field,add_sub_cancel_left,le_div_iff₀ hd]
  linarith only [support he hp 1]

def response (g : ℝ) (ψ : Wave (Site L)) := torusEnergy 0 1 g ψ / volume L

theorem response_eq (g : ℝ) (hm : mass ψ = 1) : zRate g (averaged L ψ) = response g ψ :=
  average_physical hm _ _ _

theorem separation (he : Even (L+3)) (hd : 0 < d) (hu : d ≤ 1) {φ : Wave (Site L)}
    (hp : TorusGround (1/2) (1-d) g ψ) (hq : TorusGround (1/2) (1+d) g φ) :
    jump g - 8*(4+8*|g|)/(((L:ℝ)+3)*d) ≤
      slope (FiniteSweep.level L g) (1-d) 1 - slope (FiniteSweep.level L g) 1 (1+d) ∧
    slope (FiniteSweep.level L g) (1-d) 1 - slope (FiniteSweep.level L g) 1 (1+d) ≤ response g ψ - response g φ := by
  constructor
  · refine le_trans ?_ (sub_le_sub (left L g hd) (right L g hd))
    refine le_of_eq ?_
    rw [jump,leftRate,rightRate,loss,loss,abs_of_nonneg (sub_nonneg.mpr hu),abs_of_pos (show 0 < 1+d by positivity)]
    ring
  rw [← response_eq _ hp.1,← response_eq _ hq.1]
  exact sub_le_sub (left_support he hd hp) (right_support he hd hq)

end Surface
end FrustratedXXZ
