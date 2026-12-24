module

public import XXZ.TurnInverse

/-!
# Bond invariance in the antiferromagnetic gauge on the full two-spin algebra
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Neel

open CellOrder Finset Matrix

variable {a b : ℝ}
variable {X : Type} [Fintype X] {m : Table X} {U : Op X}

def cosine (a b : ℝ) := a^2 - b^2
def sine (a b : ℝ) := 2*a*b

theorem turn_unit_circle (h : a^2+b^2=1) : cosine a b ^ 2 + sine a b ^ 2 = 1 := by
  unfold cosine sine
  linear_combination (a^2+b^2+1)*h

def horizontal (i : X) := ladder i false + ladder i true
def lateral (i : X) := ladder i false - ladder i true
def vertical (i : X) := 2 • hop i i - (1 : Op X)

theorem Rotation.x (h : Rotation a b U) (i : X) :
    act U (horizontal i) = (cosine a b : ℂ) • horizontal i - (sine a b : ℂ) • vertical i := by
  simp only [horizontal,act_add,h.letter,changed,Bool.not_true,Bool.not_false,cosine,sine,
    vertical,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_ofNat,two_smul]
  module

theorem Rotation.y (h : Rotation a b U) (i : X) :
    act U (lateral i) = lateral i := by
  have hc : (a:ℂ)^2+(b:ℂ)^2 = 1 := by exact_mod_cast h.unit
  simp only [lateral,act_sub,h.letter,changed,Bool.not_true,Bool.not_false]
  conv_rhs => rw [← one_smul ℂ (ladder i false - ladder i true),← hc]
  module

theorem Rotation.z (h : Rotation a b U) (i : X) :
    act U (vertical i) = (sine a b : ℂ) • horizontal i + (cosine a b : ℂ) • vertical i := by
  have hc : (a:ℂ)^2+(b:ℂ)^2 = 1 := by exact_mod_cast h.unit
  have ho := congrArg (fun z : ℂ => z • (1 : Op X)) hc
  simp only [one_smul] at ho
  simp only [vertical,act_sub,two_smul,act_add,h.number,turn_number,h.gate.one,cosine,
    sine,horizontal,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_ofNat]
  linear_combination (norm := module) ho

def interaction (i j : X) :=
  horizontal i * horizontal j - lateral i * lateral j + vertical i * vertical j

theorem Rotation.interaction (h : Rotation a b U) (i j : X) :
    act U (Neel.interaction i j) = Neel.interaction i j := by
  have he : (cosine a b : ℂ)^2+(sine a b : ℂ)^2 = 1 := by exact_mod_cast turn_unit_circle h.unit
  have ho := congrArg (fun z : ℂ => z • (horizontal i*horizontal j+vertical i*vertical j)) he
  simp only [one_smul] at ho
  simp only [Neel.interaction,act_add,act_sub,h.gate.act_mul,h.x,h.y,h.z,mul_add,add_mul,
    mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm]
  linear_combination (norm := module) ho

theorem interaction_eq (i j : X) :
    interaction i j = 2 • (ladder i true * ladder j false + ladder i false * ladder j true) +
        4 • (hop i i * hop j j) - 2 • hop i i - 2 • hop j j + 1 := by
  simp only [interaction,horizontal,lateral,vertical,mul_add,add_mul,mul_sub,sub_mul,one_mul,
    mul_one,smul_mul_assoc,mul_smul_comm]
  noncomm_ring

theorem invariant_pair (h : a^2+b^2=1) (hm : m ∈ ensembles X) (i j : X) :
    moment (spin a b m) (interaction i j) = moment m (interaction i j) := by
  obtain ⟨U,hu⟩ := rotation X h
  rw [hu.moment_eq (ensemble_family hm),hu.interaction]

end Neel

end XY.Square
