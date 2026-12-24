module

public import J1J2.OctContact

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Octet

open Sector

variable {ω : State} {K g c d e f Q x : ℝ}

variable {s : Sheet} {l : List (Link 8)} {A B C D P : ℤ}

def unit : ℤ := 4*2^34

/-- Coefficients are in units of 10⁻⁷. The three longer separations
are fixed by the axial observation window. -/
def Record (l : List (Link 8)) (s : Sheet) (A B C D P : ℤ) :=
  sumAt Link.t l 0 = unit*A ∧ sumAt Link.z l 0 = unit*(-B) ∧
  sumAt Link.t l 1 = unit*C ∧ sumAt Link.z l 1 = unit*D ∧
  sumAt Link.t l 2 = unit*(-1250000) ∧ sumAt Link.z l 2 = 0 ∧
  sumAt Link.t l 3 = unit*(-1875000) ∧ sumAt Link.z l 3 = 0 ∧
  sumAt Link.t l 4 = unit*(-312500) ∧ sumAt Link.z l 4 = 0 ∧
  s.cap + (s.err:ℤ)*256 = 4*unit*P

theorem simplify (t : Shell → ℝ) :
    ∑ a, t a = t 0 + t 1 + t 2 + t 3 + t 4 := by
  simp only [Shell,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change t 0 + (t 1 + (t 2 + (t 3 + t 4))) = _
  ring

theorem Record.cost (hr : Record l s A B C D P) (hv : Accepted l s)
    (h : TI ω) (hb : Balanced ω) :
    (A:ℝ)*cNN ω+(B:ℝ)*dNN ω+(C:ℝ)*cDiag ω+(D:ℝ)*dDiag ω -
      10000000*far (transverseKernel ω) ≤ (P:ℝ) := by
  have ht := averaged hv h hb
  obtain ⟨a,b,c,d,p,q,r,t,u,v,y⟩ := hr
  obtain ⟨i,j,k,m⟩ := near_averages h hb
  have hy : (s.cap:ℝ) + (s.err:ℝ)*256 = 4*(unit:ℝ)*(P:ℝ) := by exact_mod_cast y
  rw [test,simplify,a,b,c,d,p,q,r,t,u,v,i,j,k,m] at ht
  unfold unit at ht hy
  norm_num at ht hy
  unfold far
  linarith only [ht,hy]

end Octet
end FrustratedXXZ
