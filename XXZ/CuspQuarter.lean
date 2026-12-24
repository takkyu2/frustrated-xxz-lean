module

public import XXZ.CuspFrame

/-!
# The anomalous pair term in a staggered quarter-turn
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset CellOrder Neel Pulse.Axis

variable {t K μ a b p q : ℝ} {L : ℕ} {ω η ξ : State}
  {x y : Cell} {z : ℂ}

theorem quarter (hw : Local ω) (hn : x ≠ y)
    (hs : a^2+b^2=1) (hc : Neel.cosine a b=0) (hd : sine a b=1) :
    longitudinalBond (spin a b ω) x y = 2 * (corr ω x y).re + 2 * (ω [(x,false),(y,false)]).re := by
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
  have hn' : ω [(x,true),(y,true)] = conj (ω [(x,false),(y,false)]) :=
    adjoint hw hn.symm false
  rw [← hl]
  simp only [one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),one_mul,zero_mul,add_zero,horizontal,
    add_mul,mul_add,moment_add,he,Complex.add_re,hv,
    hn',Complex.conj_re]
  unfold corr
  ring

theorem quarter_bond (hw : Local ω)
    (hs : a^2+b^2=1) (hc : Neel.cosine a b=0) (hd : sine a b=1) (x : Cell) (e : Bool) :
    longitudinalBond (meridian a b ω) x (x+step e) = -2 * (corr ω x (x+step e)).re -
      2 * (ω [(x,false),(x+step e,false)]).re := by
  have hn : x ≠ x + step e := by cases e <;> simp [step]
  have he : signAt x * signAt (x+step e) = -1 := by
    simp only [signAt,← Complex.ofReal_mul,stagger_add,stagger_step,← mul_assoc,stagger_unit,
      one_mul,Complex.ofReal_neg,Complex.ofReal_one]
  have hz : gauge ω [(x,false),(x+step e,false)] = -ω [(x,false),(x+step e,false)] := by
    simp [Neel.gauge,XY.rotate,wordPhase,he]
  rw [meridian,longitudinalBond,gauge_joint,gauge_diag,gauge_diag,
    ← longitudinalBond,quarter (gauge_local hw) hn hs hc hd,gauge_corr,hz,he,
    neg_one_mul,Complex.neg_re,Complex.neg_re]
  ring

end XY.Square.Cusp
