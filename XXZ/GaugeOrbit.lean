module

public import XXZ.SpinCost

/-!
# Staggered gauge, real meridians and the physical bond energy
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Neel

open CellOrder Finset Matrix

variable {L : ℕ} {t K μ a b c d : ℝ} {ω η ξ : State} {x y : Cell}
  {w v : Word Cell} {z : ℂ}

def signAt (x : Cell) := (stagger x : ℂ)
def gauge (ω : State) := rotate signAt ω
def meridian (a b : ℝ) (ω : State) := gauge (spin a b (gauge ω))

theorem sign_unit (x) : ‖signAt x‖ = 1 := by simp [signAt,stagger_abs]
theorem sign_sq (x) : signAt x * signAt x = 1 := by
  rw [signAt,← Complex.ofReal_mul,stagger_unit,Complex.ofReal_one]
theorem gauge_twice (ω : State) : gauge (gauge ω) = ω := by
  simpa only [gauge,show (fun i => conj (signAt i)) = signAt from funext (fun i => Complex.conj_ofReal _)] using rotate_inv signAt sign_unit ω

theorem gauge_local (h : Local ω) : Local (gauge ω) := h.valid.rotate sign_unit

theorem gauge_period (hl : Even (L+3)) (h : Repeats L ω) : Repeats L (gauge ω) := by
  apply Stationary.rotate (S := stride L) h sign_unit
  intro x i
  change signAt ((L+3) • x + i) = signAt i
  rw [signAt,stagger_add,even_sign hl,one_mul]
  rfl

theorem gauge_mid (h : Mid ω η ξ) : Mid (gauge ω) (gauge η) (gauge ξ) := by
  intro w
  rw [gauge,gauge,gauge,rotate,rotate,rotate,h w]
  ring

theorem meridian_period (hl : Even (L+3)) (hs : a^2+b^2=1) (h : Repeats L ω) :
    Repeats L (meridian a b ω) :=
  gauge_period hl (spin_period hs (gauge_period hl h))

theorem meridian_inverse (hs : a^2+b^2=1) (h : Local ω) :
    meridian a (-b) (meridian a b ω) = ω := by
  rw [meridian,meridian,gauge_twice,reverse_spin hs (gauge_local h),gauge_twice]

theorem meridian_mid (a b : ℝ) (h : Mid ω η ξ) :
    Mid (meridian a b ω) (meridian a b η) (meridian a b ξ) :=
  gauge_mid (spin_mid a b (gauge_mid h))

theorem gauge_corr (ω : State) (x y : Cell) :
    corr (gauge ω) x y = signAt x * signAt y * corr ω x y := by
  simp [corr,gauge,rotate,wordPhase,signAt]

theorem gauge_diag (ω : State) (x : Cell) : corr (gauge ω) x x = corr ω x x := by
  rw [gauge_corr,sign_sq,one_mul]

theorem gauge_joint (ω : State) (x y : Cell) : joint (gauge ω) x y = joint ω x y := by
  have he : wordPhase signAt [(x,true),(x,false),(y,true),(y,false)] = 1 := by
    simp only [wordPhase,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one,
      Bool.false_eq_true,ite_true,ite_false,show ∀ z, conj (signAt z) = signAt z
        from fun z => Complex.conj_ofReal _,sign_sq]
  rw [joint,joint,gauge,rotate,he,one_mul]

def cost (ω : State) (x y : Cell) :=
  -4 * (corr ω x y).re + 4 * joint ω x y - 2 * (corr ω x x).re - 2 * (corr ω y y).re

theorem cost_exchange (ω : State) (x : Cell) (e : Bool) :
    cost ω x (x+step e) = exchange (gauge ω) x (x+step e) := by
  have he : signAt x * signAt (x+step e) = -1 := by
    simp only [signAt,← Complex.ofReal_mul,stagger_add,stagger_step,← mul_assoc,stagger_unit,
      one_mul,Complex.ofReal_neg,Complex.ofReal_one]
  rw [cost,exchange,gauge_diag,gauge_diag,gauge_joint,gauge_corr,he,neg_one_mul,Complex.neg_re]
  ring

theorem meridian_cost (hs : a^2+b^2=1) (hw : Local ω) (x : Cell) (e : Bool) :
    cost (meridian a b ω) x (x+step e) = cost ω x (x+step e) := by
  have he : x ≠ x+step e := by
    cases e <;> simp [step]
  rw [cost_exchange,cost_exchange,meridian,gauge_twice,exchange_spin hs (gauge_local hw) he]

end Neel

end XY.Square
