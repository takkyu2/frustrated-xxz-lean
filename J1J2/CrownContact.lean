module

public import J1J2.CrownWindow
public import J1J2.CrownSum

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Crown

open Sector TorusFee

variable {ω : State} {K g r c d e f x y Q : ℝ}

variable {v : Cell → ℝ}

theorem neg_pair (i j : ℤ) : -((i,j):Cell) = (-i,-j) := rfl

theorem singles (h : ∀ i, v (-i) = v i) :
    average v 0 = axialMean v step ∧ average v 1 = axialMean v diagStep := by
  have h1 := h (1,0)
  have h2 := h (0,1)
  have h3 := h (1,1)
  have h4 := h (1,-1)
  norm_num [average,orbit,ray,axialMean,diagStep,step,Prod.mk_sub_mk,Prod.mk_add_mk,
    neg_pair] at h1 h2 h3 h4 ⊢
  constructor <;> linarith only [h1,h2,h3,h4]

theorem near_averages (h : TI ω) (hb : Balanced ω) :
    average (transverseKernel ω) 0 = cNN ω ∧ average (transverseKernel ω) 1 = cDiag ω ∧
    average (zPair ω) 0 = -dNN ω ∧ average (zPair ω) 1 = dDiag ω := by
  have ht := singles (v:=transverseKernel ω) (kernel_even (kernel_pos false h))
  have hz := singles (z_even h)
  rw [ht.1,ht.2,hz.1,hz.2,dNN,neg_neg,dDiag,← hb.near_eq,
    cDiag,axialMean,axialMean,axialMean,← (hb _ (diagonal_ne false).symm).1,
    ← (hb _ (diagonal_ne true).symm).1]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem average_cap (hv : ∀ i, |v i| ≤ 1/4) (a : Shell) : |average v a| ≤ 1/4 := by
  unfold average orbit
  generalize ray a = p
  rcases p with ⟨i,j⟩
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,abs_le]
  constructor <;> linarith only [abs_le.mp (hv (i,j)),abs_le.mp (hv (-i,-j)),
    abs_le.mp (hv (i,-j)),abs_le.mp (hv (-i,j)),abs_le.mp (hv (j,i)),
    abs_le.mp (hv (-j,-i)),abs_le.mp (hv (j,-i)),abs_le.mp (hv (-j,i))]

def distant (v : Cell → ℝ) :=
  0.09375*average v 2 + 0.234375*average v 3 + 0.0703125*average v 4 +
    0.0703125*average v 5 + 0.0703125*average v 6

set_option maxHeartbeats 5000000 in
theorem contact_eq (he : ∀ i, v (-i) = v i) :
    contactW v = 0.0859375*v 0 + 0.1953125*average v 0 + 0.1796875*average v 1 + distant v := by
  have h0 := he (2,1)
  have h1 := he (2,-1)
  have h2 := he (1,2)
  have h3 := he (1,-2)
  have h4 := he (1,0)
  have h5 := he (0,1)
  have h6 := he (2,0)
  have h7 := he (0,2)
  have h8 := he (2,2)
  have h9 := he (2,-2)
  have h10 := he (3,1)
  have h11 := he (3,-1)
  have h12 := he (1,3)
  have h13 := he (1,-3)
  have h14 := he (1,1)
  have h15 := he (1,-1)
  norm_num [contactW,walk,drift,average,distant,orbit,ray,step,diagStep,
    show (0:Cell) = (0,0) by rfl,Prod.mk_sub_mk,Prod.mk_add_mk,neg_pair]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ⊢
  rw [show v (0,0)=v 0 by rfl]
  simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
  ring

theorem physical (h : TI ω) (hb : Balanced ω) :
    contactW (transverseKernel ω) =
      0.021484375 + 0.1953125*cNN ω + 0.1796875*cDiag ω + distant (transverseKernel ω) := by
  rw [contact_eq (v:=transverseKernel ω) (kernel_even (kernel_pos false h)),xx_zero h,
    (near_averages h hb).1,(near_averages h hb).2.1]
  ring

theorem distant_cap (h : TI ω) : |distant (transverseKernel ω)| ≤ 0.134765625 := by
  have hp (a) := abs_le.mp (average_cap (x_cap h) a)
  rw [distant,abs_le]
  constructor <;> linarith only [hp 2,hp 3,hp 4,hp 5,hp 6]

end Crown
end FrustratedXXZ
