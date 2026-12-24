module

public import J1J2.CrownContact

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Crown

open Sector

variable {ω : State} {K g r c d e f x y Q : ℝ}

variable {s : Fold.Prices} {l : List (Link 12)} {A B C D P : ℤ}

def unit : ℤ := 16*2^34
def scale : ℤ := 2^32

/-- Signed local upper bound whose long-distance terms are fixed by the four-by-four cross window,
with coefficients stored in units of 2⁻³². -/
def Record (l : List (Link 12)) (s : Fold.Prices) (A B C D P : ℤ) :=
  sumAt Link.t l 0 = unit*A ∧ sumAt Link.z l 0 = unit*(-B) ∧
  sumAt Link.t l 1 = unit*C ∧ sumAt Link.z l 1 = unit*D ∧
  sumAt Link.t l 2 = unit*(-402653184) ∧ sumAt Link.z l 2 = 0 ∧
  sumAt Link.t l 3 = unit*(-1006632960) ∧ sumAt Link.z l 3 = 0 ∧
  sumAt Link.t l 4 = unit*(-301989888) ∧ sumAt Link.z l 4 = 0 ∧
  sumAt Link.t l 5 = unit*(-301989888) ∧ sumAt Link.z l 5 = 0 ∧
  sumAt Link.t l 6 = unit*(-301989888) ∧ sumAt Link.z l 6 = 0 ∧
  s.cap + (s.err:ℤ)*4096 = 4*unit*P

theorem Record.cost (hr : Record l s A B C D P) (hv : Accepted l s)
    (h : TI ω) (hb : Balanced ω) :
    (A:ℝ)*cNN ω+(B:ℝ)*dNN ω+(C:ℝ)*cDiag ω+(D:ℝ)*dDiag ω -
      (scale:ℝ)*distant (transverseKernel ω) ≤ (P:ℝ) := by
  have ht := averaged hv h hb
  obtain ⟨a,b,c,d,p,q,r,t,u,v,w,x,y,z,hh⟩ := hr
  obtain ⟨i,j,k,m⟩ := near_averages h hb
  have hy : (s.cap:ℝ) + (s.err:ℝ)*4096 = 4*(unit:ℝ)*(P:ℝ) := by exact_mod_cast hh
  rw [test,simplify,a,b,c,d,p,q,r,t,u,v,w,x,y,z,i,j,k,m] at ht
  unfold unit at ht hy
  norm_num at ht hy
  unfold distant scale
  norm_num
  linarith only [ht,hy]

end Crown
end FrustratedXXZ
