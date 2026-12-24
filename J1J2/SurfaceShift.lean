module

public import J1J2.SurfaceSecants
public import J1J2.TorusXY

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace Surface

variable {L : ℕ} {t K g : ℝ} {ω : State} {ψ : Wave (Site L)}

open TorusWindow

/-- Selector for the two sides of isotropy: false selects η < 1 and true selects η > 1. -/
def shift (a : Bool) (d : ℝ) := if a then 1+d else 1-d
def extreme (a : Bool) (g : ℝ) := if a then rightRate g else leftRate g
def face (a : Bool) (x : ℝ) := if a then -x else x
def secant (L : ℕ) (g K : ℝ) := slope (FiniteSweep.level L g) 1 K

variable {a : Bool} {d : ℝ}

theorem flip (a : Bool) (x : ℝ) : face a (face a x) = x := by cases a <;> simp [face]

theorem compact_face (a : Bool) : Continuous (face a) := by
  cases a
  · exact continuous_id
  exact continuous_id.neg

theorem toward (a : Bool) (g : ℝ) (hw : Ground (1/2) 1 g ω) :
    face a (zRate g ω) ≤ face a (extreme a g) := by
  obtain ⟨_,_,_,_,_,_,hr⟩ := rate_range g
  cases a
  · exact (hr _ hw).2
  exact neg_le_neg (hr _ hw).1

theorem squeeze (he : Even (L+3)) (hd : 0 < d)
    (hp : TorusGround (1/2) (shift a d) g ψ) :
    face a (extreme a g) - loss L g d (shift a d) ≤ face a (secant L g (shift a d)) ∧
    face a (secant L g (shift a d)) ≤ face a (response g ψ) := by
  rw [← response_eq g hp.1]
  cases a
  · simp only [face,extreme,shift,Bool.false_eq_true,ite_false,secant,slope_comm _ 1 (1-d)]
    exact ⟨left L g hd,left_support he hd hp⟩
  · simp only [face,extreme,shift,ite_true,secant]
    exact ⟨by linarith only [right L g hd],neg_le_neg (right_support he hd hp)⟩

variable {N : ℕ → ℕ} {G D Y : ℕ → ℝ} {φ : ∀ n, Wave (Site (N n))}

theorem converging (b : Boxes N φ (fun _ => 1/2) Y G) (hω : converges φ ω)
    (hg : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun n => response (G n) (φ n)) atTop (𝓝 (zRate g ω)) := by
  have hs : Tendsto (fun n => averaged (N n) (φ n)) atTop (𝓝 ω) :=
    Tendsto.congr (f₁:=fun n => inBox (N n) (φ n))
      (fun n => ((b.ground n).average_eq (b.even n) (b.pos n)
        (b.vertical n) (b.diag n) (b.upper n)).symm) hω
  exact (physical_limit (tendsto_const_nhds (x:=0)) (tendsto_const_nhds (x:=1)) hg hs).congr
    fun n => response_eq _ (b.ground n).1

theorem tilt (a : Bool) (hd : Tendsto D atTop (𝓝 0)) :
    Tendsto (fun n => shift a (D n)) atTop (𝓝 1) := by
  cases a
  · simpa [shift] using (tendsto_const_nhds (x:=(1:ℝ))).sub hd
  simpa [shift] using (tendsto_const_nhds (x:=(1:ℝ))).add hd

theorem cost_vanish (hd : Tendsto D atTop (𝓝 0)) (hg : Tendsto G atTop (𝓝 g))
    (hs : Tendsto (fun n => ((N n:ℝ)+3)*D n) atTop atTop) :
    Tendsto (fun n => loss (N n) (G n) (D n) (shift a (D n))) atTop (𝓝 0) := by
  exact (((tilt a hd).abs.const_add 3).mul ((hg.abs.const_mul 8).const_add 4)).div_atTop hs

end Surface
end FrustratedXXZ
