module

public import XXZ.BathStar

/-!
# A five-term real star vector with four symmetric arms
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X} {B : Frame}

abbrev Leg := Bool × Bool
def blank : Config Arm := fun _ => false
def light (p : Leg) : Config Arm
  | none => true
  | some q => decide (q = p)

theorem light_ne (p : Leg) : light p ≠ blank := fun h => Bool.false_ne_true (congrFun h none).symm
theorem light_inj : Function.Injective light := by
  intro p q h
  simpa [light] using (congrFun h (some p)).symm

def state (s : ℝ) : Wave Arm := fun σ =>
  (if σ = blank then 1 else 0) + ∑ p : Leg, if σ = light p then (s:ℂ) else 0

theorem at_blank (s : ℝ) : state s blank = 1 := by
  simp [state,fun q => (light_ne q).symm]

theorem at_light (s : ℝ) (p : Leg) : state s (light p) = s := by
  simp [state,light_ne,light_inj.eq_iff]

theorem at_zero (s : ℝ) (σ : Config Arm) (h : σ none = false) (he : σ ≠ blank) :
    state s σ = 0 := by
  have hn (p : Leg) : σ ≠ light p := fun hx => Bool.false_ne_true (h.symm.trans (congrFun hx none))
  simp [state,he,hn]

theorem expand (s : ℝ) (A : Op Arm) :
    ev (state s) A = (A *ᵥ state s) blank + (s:ℂ) * ∑ p : Leg, (A *ᵥ state s) (light p) := by
  let v := A *ᵥ state s
  have he (σ : Config Arm) : conj (state s σ) * v σ =
      (if blank = σ then v blank else 0) + ∑ p : Leg, if light p = σ then (s:ℂ) * v (light p) else 0 := by
    simp only [state,map_add,map_sum,add_mul,sum_mul,apply_ite (starRingEnd ℂ),
      map_one,map_zero,Complex.conj_ofReal,ite_mul,one_mul,zero_mul]
    congr 1
    · split_ifs with h k <;> simp_all
    apply sum_congr rfl
    intro p _
    split_ifs with h k <;> simp_all
  change (∑ σ, conj (state s σ) * v σ) = _
  simp_rw [he]
  rw [sum_add_distrib,sum_comm (f := fun σ p => if light p = σ then (s:ℂ)*v (light p) else 0)]
  simp only [sum_ite_eq,mem_univ,ite_true,← mul_sum]
  rfl

def denom (s : ℝ) := 1 + 4*s^2

theorem state_mass (s : ℝ) : mass (state s) = denom s := by
  apply Complex.ofReal_injective
  rw [← ev_one,expand,one_mulVec,at_blank]
  simp only [at_light,sum_const,card_univ,Leg,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,denom]
  push_cast
  ring

end XY.Square.Bath
