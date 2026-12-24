module

public import XXZ.BoardResult

/-!
# Symmetric tilts of the two-site longitudinal observable
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}

variable {m : Table X} {p q h : ℝ}

def zz (m : Table X) (i j : X) : ℝ := (moment m (vertical i * vertical j)).re

theorem tilt_formula (hm : m ∈ ensembles X) (hs : a^2+b^2=1) (i j : X) :
    zz (spin a b m) i j = Neel.sine a b ^ 2 * (moment m (horizontal i * horizontal j)).re +
      Neel.cosine a b ^ 2 * zz m i j + Neel.sine a b * Neel.cosine a b *
      ((moment m (horizontal i * vertical j)).re + (moment m (vertical i * horizontal j)).re) := by
  obtain ⟨U,hu⟩ := rotation X hs
  rw [zz,hu.moment_eq (ensemble_family hm),hu.gate.act_mul,hu.z,hu.z]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,moment_add,moment_smul,
    Complex.add_re,Complex.re_ofReal_mul,zz]
  ring

theorem pair_tilt (hm : m ∈ ensembles X) (hs : a^2+b^2=1) (hp : p^2+q^2=1)
    (hc : Neel.cosine p q = 0) (hd : Neel.sine p q = 1) (i j : X) :
    zz (spin a b m) i j + zz (spin a (-b) m) i j = 2 * zz m i j +
      2 * Neel.sine a b ^ 2 * (zz (spin p q m) i j - zz m i j) := by
  have hs' : a^2+(-b)^2=1 := by simpa using hs
  rw [tilt_formula hm hs,tilt_formula hm hs',tilt_formula hm hp,hc,hd,
    show Neel.sine a (-b) = - Neel.sine a b by simp [Neel.sine],show Neel.cosine a (-b) = Neel.cosine a b by simp [Neel.cosine]]
  linear_combination 2 * zz m i j * turn_unit_circle hs

theorem read_zz (hm : m ∈ ensembles X) (i j : X) :
    zz m i j = 4 * joint m i j - 2 * pair m i i - 2 * pair m j j + 1 := by
  have hf : Rep m := ensemble_family hm
  have h0 : moment m (1 : Op X) = 1 := by
    rw [← wordOp_nil,hf.word,ensemble_empty hm]
  have hn (i : X) : (moment m (hop i i)).re = pair m i i := by
    rw [← hop_word,hf.word]; rfl
  have hj : (moment m (hop i i * hop j j)).re = joint m i j := by
    rw [← joint_word,hf.word]; rfl
  simp only [zz,vertical,two_smul,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,
    moment_add,moment_sub,Complex.add_re,Complex.sub_re,h0,Complex.one_re,hn,hj]
  ring

end Axis

end XY.Square.Pulse
