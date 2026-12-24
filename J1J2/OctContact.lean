module

public import J1J2.OctSum
public import J1J2.AxialOrder

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Octet

open Sector

variable {ω : State} {K g c d e f Q x : ℝ}

open TorusFee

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

def far (v : Cell → ℝ) := average v 2/8 + 3*average v 3/16 + average v 4/32

set_option maxHeartbeats 2500000 in
theorem contact_eq (v : Cell → ℝ) :
    contact v = v 0/8 + 9*average v 0/32 + average v 1/4 + far v := by
  norm_num [TorusFee.contact,walk,drift,average,far,orbit,ray,step,show (0:Cell) = (0,0) by rfl,Prod.mk_sub_mk,Prod.mk_add_mk,
    neg_pair]
  rw [show v (0,0)=v 0 by rfl]
  ring

theorem physical_contact (h : TI ω) (hb : Balanced ω) :
    contact (transverseKernel ω) = 1/32 + 9*cNN ω/32 + cDiag ω/4 + far (transverseKernel ω) := by
  rw [contact_eq,xx_zero h,(near_averages h hb).1,(near_averages h hb).2.1]
  ring

theorem average_cap (hv : ∀ i, |v i| ≤ 1/4) (a : Shell) : |average v a| ≤ 1/4 := by
  unfold average orbit
  generalize ray a = p
  rcases p with ⟨i,j⟩
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,abs_le]
  constructor <;> linarith only [abs_le.mp (hv (i,j)),abs_le.mp (hv (-i,-j)),
    abs_le.mp (hv (i,-j)),abs_le.mp (hv (-i,j)),abs_le.mp (hv (j,i)),
    abs_le.mp (hv (-j,-i)),abs_le.mp (hv (j,-i)),abs_le.mp (hv (-j,i))]

theorem far_cap (h : TI ω) : |far (transverseKernel ω)| ≤ 11/128 := by
  have hp (a) := abs_le.mp (average_cap (x_cap h) a)
  rw [far,abs_le]
  constructor <;> linarith only [hp 2,hp 3,hp 4]

end Octet
end FrustratedXXZ
