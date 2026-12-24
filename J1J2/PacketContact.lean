module

public import J1J2.PacketWindow
public import J1J2.OctVerify

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Packet

open TorusFee Octet

variable {ω : State} {K g r c d e f x y Q : ℝ}

open Sector

def distant (v : Cell → ℝ) := 0.12*Octet.average v 2 + 0.2*Octet.average v 3 + 0.08*Octet.average v 4

set_option maxHeartbeats 3000000 in
theorem contact_eq {v : Cell → ℝ} (he : ∀ i, v (-i) = v i) :
    contactW v = 0.14*v 0 + 0.22*Octet.average v 0 + 0.24*Octet.average v 1 + distant v := by
  have h1 := he (2,1)
  have h2 := he (2,-1)
  have h3 := he (1,2)
  have h4 := he (1,-2)
  have h5 := he (1,0)
  have h6 := he (0,1)
  norm_num [contactW,walk,drift,Octet.average,distant,Octet.orbit,ray,step,diagStep,
    show (0:Cell) = (0,0) by rfl,Prod.mk_sub_mk,Prod.mk_add_mk,
    neg_pair] at h1 h2 h3 h4 h5 h6 ⊢
  rw [show v (0,0)=v 0 by rfl]
  simp only [h1,h2,h3,h4,h5,h6]
  ring

theorem physical (h : TI ω) (hb : Balanced ω) :
    contactW (transverseKernel ω) =
      0.035 + 0.22*cNN ω + 0.24*cDiag ω + distant (transverseKernel ω) := by
  rw [contact_eq (v:=transverseKernel ω) (kernel_even (kernel_pos false h)),xx_zero h,
    (near_averages h hb).1,(near_averages h hb).2.1]
  ring

theorem distant_cap (h : TI ω) : |distant (transverseKernel ω)| ≤ 0.1 := by
  have hp (a) := abs_le.mp (average_cap (x_cap h) a)
  rw [distant,abs_le]
  constructor <;> linarith only [hp 2,hp 3,hp 4]

variable {s : Sheet} {l : List (Link 8)} {A B C D P : ℤ}

/-- Coefficients are in units of 10⁻⁷. The three longer separations
are fixed by the axial observation window. -/
def Record (l : List (Link 8)) (s : Sheet) (A B C D P : ℤ) :=
  sumAt Link.t l 0 = Octet.unit*A ∧ sumAt Link.z l 0 = Octet.unit*(-B) ∧
  sumAt Link.t l 1 = Octet.unit*C ∧ sumAt Link.z l 1 = Octet.unit*D ∧
  sumAt Link.t l 2 = Octet.unit*(-1200000) ∧ sumAt Link.z l 2 = 0 ∧
  sumAt Link.t l 3 = Octet.unit*(-2000000) ∧ sumAt Link.z l 3 = 0 ∧
  sumAt Link.t l 4 = Octet.unit*(-800000) ∧ sumAt Link.z l 4 = 0 ∧
  s.cap + (s.err:ℤ)*256 = 4*Octet.unit*P

theorem Record.cost (hr : Record l s A B C D P) (hv : Accepted l s)
    (h : TI ω) (hb : Balanced ω) :
    (A:ℝ)*cNN ω+(B:ℝ)*dNN ω+(C:ℝ)*cDiag ω+(D:ℝ)*dDiag ω -
      10000000*distant (transverseKernel ω) ≤ (P:ℝ) := by
  have ht := averaged hv h hb
  obtain ⟨a,b,c,d,p,q,r,t,u,v,y⟩ := hr
  obtain ⟨i,j,k,m⟩ := near_averages h hb
  have hy : (s.cap:ℝ) + (s.err:ℝ)*256 = 4*(Octet.unit:ℝ)*(P:ℝ) := by exact_mod_cast y
  rw [Octet.test,Octet.simplify,a,b,c,d,p,q,r,t,u,v,i,j,k,m] at ht
  unfold Octet.unit at ht hy
  norm_num at ht hy
  unfold distant
  linarith only [ht,hy]

end Packet
end FrustratedXXZ
