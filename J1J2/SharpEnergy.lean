module

public import J1J2.SharpStar

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Sharp

open XY XY.Square Finset Matrix

variable {ω η : State}

open Diag Star

theorem flip_cost {m : Table Sites} (h : m ∈ ensembles Sites) :
    ∑ d : Direction, (2*XY.pair m none (some d) + mean m (diff d)) ≤ 5 := by
  have hm := ensemble_family h
  have he (d : Direction) : 2*XY.pair m none (some d) ≤ mean m (fee d) := by
    have ht := weighted_le (x:=none) (y:=some d) hm (fun _ => 1) (fee d)
      (fee_nn d) (fun σ hd _ _ => charge d σ hd)
    rwa [weighted_const hm (by simp),one_mul] at ht
  have hs := mean_le hm (F:=fun σ => ∑ d, fee d σ) (G:=fun σ => 5-count σ)
    (fun σ _ => amount σ)
  simp only [count,mean_sub,mean_const h,mean_sum] at hs
  rw [sum_add_distrib]
  exact le_sub_iff_add_le.mp ((sum_le_sum fun d _ => he d).trans hs)

theorem cost_mean (h : TI ω) (d : Direction) :
    mean (pull here ω) (diff d) = 2*rho ω - 2*joint ω 0 (offset d) := by
  let m := pull here ω
  have hm := h.1.valid.rep here
  have he : diff d = fun σ : Config Sites =>
      (if σ none then 1 else 0) + (if σ (some d) then 1 else 0) -
        2*(if σ none ∧ σ (some d) then 1 else 0) := by
    funext σ
    cases h₀ : σ none <;> cases h₁ : σ (some d) <;> norm_num [diff,h₀,h₁]
  have hp (i) : XY.pair m i i = rho ω := diag_pair h (here i)
  have hj : joint m none (some d) = joint ω 0 (offset d) := rfl
  change mean m (diff d) = _
  rw [he,mean_sub,mean_add,mean_mul,mean_num hm,mean_num hm,mean_joint hm,hp,hp,hj]
  ring

def total (ω : State) := ∑ e : Bool, XY.pair ω 0 (step e)

/-- The five-site star energy inequality holds for every translation-invariant state in the isotropic hopping basis. -/
theorem star (h : TI ω) :
    total ω - (pairs ω - 2*rho ω + 1/2) ≤ 3/4 := by
  have he := flip_cost (show pull here ω ∈ ensembles Sites from h.1 _ here)
  have ha (d : Direction) : XY.pair (pull here ω) none (some d) = XY.pair ω 0 (offset d) := rfl
  have hp (x : Cell) : XY.pair ω 0 (-x) = XY.pair ω 0 x := by
    rw [pair_symm h.1]
    simpa using pair_shift h (-x) x
  have hj (x : Cell) : joint ω 0 (-x) = joint ω 0 x := by
    rw [joint_symm h.1]
    simpa using joint_shift h (-x) x
  simp only [ha,cost_mean h,Direction,Fintype.sum_prod_type,Fintype.sum_bool,
    offset,ite_true,Bool.false_eq_true,ite_false,hp,hj] at he
  simp only [total,pairs,Fintype.sum_bool]
  linarith only [he]

end FrustratedXXZ.Sharp
