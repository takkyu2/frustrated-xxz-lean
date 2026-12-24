module

public import XXZ.TiltPair
public import XXZ.AxialChoice

/-!
# A quarter-turn of symmetric nearest-neighbour correlations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Neel

open CellOrder Finset Matrix Pulse.Axis

variable {L : ℕ} {t K a b : ℝ} {ω : State} {x y : Cell}

def longitudinalBond (ω : State) (x y : Cell) : ℝ :=
  4*joint ω x y - 2*(corr ω x x).re - 2*(corr ω y y).re + 1

theorem quarter_read (hw : Local ω) (hz : Symmetric ω) (hn : x ≠ y)
    (hs : a^2+b^2=1) (hc : cosine a b=0) (hd : sine a b=1) :
    longitudinalBond (spin a b ω) x y = 2 * (corr ω x y).re := by
  let F : Finset Cell := {x,y}
  let i : F := ⟨x,by simp [F]⟩
  let j : F := ⟨y,by simp [F]⟩
  let f := inPatch F
  have hm := hw.valid.rep f
  have he (u v : Bool) : moment (pull f ω) (ladder i u * ladder j v) =
      ω [(x,u),(y,v)] := by
    rw [← show wordOp [(i,u),(j,v)] = ladder i u * ladder j v by simp,hm.word]
    rfl
  have hp : pull f (spin a b ω) = spin a b (pull f ω) := by
    funext w
    exact spin_relabel ..
  have hl := read_zz (m:=pull f (spin a b ω)) (local_spin hs hw _ f) i j
  rw [hp,tilt_formula (m:=pull f ω) (hw _ f) hs,hc,hd,← hp] at hl
  change _ = longitudinalBond (spin a b ω) x y at hl
  have hv : (ω [(x,false),(y,true)]).re = (corr ω x y).re := local_holes_pair hw hn
  rw [← hl]
  simp only [one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),one_mul,zero_mul,add_zero,horizontal,
    add_mul,mul_add,moment_add,he,Complex.add_re,hv,
    hz [(x,false),(y,false)] (by norm_num [charge]),
    hz [(x,true),(y,true)] (by norm_num [charge]),Complex.zero_re]
  unfold corr
  ring

theorem meridian_bond (hw : Local ω) (hz : Symmetric ω)
    (hs : a^2+b^2=1) (hc : cosine a b=0) (hd : sine a b=1) (x : Cell) (e : Bool) :
    longitudinalBond (meridian a b ω) x (x+step e) = -2 * (corr ω x (x+step e)).re := by
  have hp : Symmetric (gauge ω) := fun w h => by rw [gauge,rotate,hz w h,mul_zero]
  have hn : x ≠ x + step e := by cases e <;> simp [step]
  have he : signAt x * signAt (x+step e) = -1 := by
    simp only [signAt,← Complex.ofReal_mul,stagger_add,stagger_step,← mul_assoc,stagger_unit,
      one_mul,Complex.ofReal_neg,Complex.ofReal_one]
  rw [meridian,longitudinalBond,gauge_joint,gauge_diag,gauge_diag,
    ← longitudinalBond,quarter_read (gauge_local hw) hp hn hs hc hd,gauge_corr,he,
    neg_one_mul,Complex.neg_re]
  ring

end XY.Square.Neel
