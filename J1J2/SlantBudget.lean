module

public import J1J2.SlantWalk
public import J1J2.CuspLinear

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Slant

open XY XY.Square XY.Square.Instrument XY.Square.Switch Neel Finset Matrix

variable {ω η : State} {k : Cell → ℝ} {I O : Type} [Fintype I] [Fintype O]

open Cusp Time Expansion Selection Pulse.Iso CuspBound
open scoped ComplexOrder
variable {s : Series (1/2) 1 (2*1) η} {j : Cell}

theorem single_step (hs : ∀ n, PureField (s.p n)) (i j : Cell) (b d : Bool) :
    (4/3*(1/2:ℝ)^32) * ((1/2) * (η (mask j d ++ duo (j+step b) i d)).re) ≤
      4*((η (duo j i d)).re + (1/2:ℝ)^3841) := by
  obtain ⟨P,hp,hm⟩ := Time.orbit hs zone
  have hh : (0:ℝ) < 4/3*(1/2:ℝ)^32 := by positivity
  have ht := Taylor.derivative_bound (Time.eqn hp (mask j d)) six
    (by norm_num) (w:=duo j i d) (by simp [duo])
    (fun y => sandwich hs hm j d (duo j i d) (y:=y))
    (by decide : 0 < 1920) hh (by norm_num)
  have he : P (mask j d) 0 = fun w => η (mask j d ++ w) := funext (hp.1 _)
  rw [he] at ht
  exact (mul_le_mul_of_nonneg_left (drift s i j b d) hh.le).trans ht

theorem propagate (hs : ∀ n, PureField (s.p n)) (hl : Local η) (hn : 0 ≠ j) (b : Bool) :
    (4/3*(1/2:ℝ)^36) * signal η (j+step b) ≤ signal η j + (1/2:ℝ)^3841 := by
  have hm : j ≠ j + step b := by simpa using (step_ne b).symm
  have ht := single_step hs 0 j b true
  have hf := single_step hs 0 j b false
  have ha : (η (duo j 0 true)).re = (η (duo j 0 false)).re := by
    simpa using congrArg Complex.re (Cusp.adjoint hl hn false)
  rw [ha] at ht
  unfold CuspBound.signal
  rw [← Cusp.complement s j false,Complex.add_re,Bool.not_false,CuspBound.flip s hl hn hm]
  generalize (1/2:ℝ)^3841 = E at *
  linarith only [ht,hf]

def budget (n : ℕ) := (1/2:ℝ)^(14+36*n)

theorem debit (n : ℕ) : (4/3*(1/2:ℝ)^36) * budget n = 4/3*budget (n+1) := by
  unfold budget
  rw [mul_assoc,← pow_add,show 14+36*(n+1) = 36+(14+36*n) by omega]

theorem bonus_floor (h : Top (1/2) η) (hr : 81/10000 ≤ radiusSq) :
    (1/2:ℝ)^3830 ≤ Cusp.bonus η := by
  obtain ⟨s,hs⟩ := source h
  apply walk h hr budget le_rfl
  · intro m n hmn
    exact pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (by omega : 14+36*m ≤ 14+36*n)
  intro n hn j b hj he
  have ht := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4/3*(1/2:ℝ)^36)).trans
    (propagate hs h.1.1.1 hj b)
  rw [debit] at ht
  have he' : (1/2:ℝ)^3841 ≤ budget (n+1) / 4 := by
    rw [budget,show ∀ x : ℝ, x/4 = x*(1/2)^2 by intro; ring,← pow_add]
    exact pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (by omega : 14+36*(n+1)+2 ≤ 3841)
  have hp : 0 < budget (n+1) := by unfold budget; positivity
  generalize (1/2:ℝ)^3841 = E at ht he'
  linarith only [ht,he',hp]

theorem reference (hr : 81/10000 ≤ radiusSq) :
    (1/2:ℝ)^3830 ≤ jump 0 := by
  obtain ⟨ξ,hξ⟩ := top_exists (1/2)
  rw [identifies hξ hr]
  exact bonus_floor hξ hr

theorem uniform (hr : 81/10000 ≤ radiusSq) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      (1/2:ℝ)^3831 ≤ FrustratedXXZ.jump g := by
  rw [show 3831 = 3830+1 by rfl,pow_succ,← div_eq_mul_one_div]
  exact uniform_of_bonus hr fun _ h => bonus_floor h hr

end FrustratedXXZ.Slant
