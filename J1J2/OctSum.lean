module

public import J1J2.OctOrbit

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Octet

open Sector

variable {ω : State} {K g c d e f Q x : ℝ}

def sumAt (c : Link 8 → ℤ) (l : List (Link 8)) (a : Shell) :=
  (l.map fun b => if label b.x b.y = a then c b else 0).sum

def test (l : List (Link 8)) (ω : State) :=
  ∑ a, ((sumAt Link.t l a:ℝ)*average (transverseKernel ω) a +
    (sumAt Link.z l a:ℝ)*average (zPair ω) a)

theorem test_add (l : List (Link 8)) (b : Link 8) (ω : State) :
    test (b::l) ω =
      ((b.t:ℝ)*average (transverseKernel ω) (label b.x b.y) +
        (b.z:ℝ)*average (zPair ω) (label b.x b.y)) + test l ω := by
  unfold test
  simp only [sumAt,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_ite,Int.cast_zero,
    add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  ring

theorem sum_value (h : TI ω) (hb : Balanced ω) (l : List (Link 8)) :
    ∑ θ, Sector.value l (pull (place θ) ω) = 32*test l ω := by
  induction l with
  | nil => simp [Sector.value,test,sumAt]
  | cons b l ih =>
    simp only [Sector.value,List.map_cons,List.sum_cons,sum_add_distrib] at ih ⊢
    rw [link_value h hb,ih,test_add]
    ring

theorem averaged {l : List (Link 8)} {s : Sheet} (hv : Accepted l s)
    (h : TI ω) (hb : Balanced ω) :
    4 * test l ω ≤ (s.cap:ℝ)+(s.err:ℝ)*2^8 := by
  have ht := sum_le_sum (s:=univ) (fun θ _ => hv.cost (m:=pull (place θ) ω) (h.1 Node (place θ)))
  rw [sum_value h hb,sum_const,card_univ,nsmul_eq_mul] at ht
  norm_num [Node] at ht
  linarith only [ht]

end Octet
end FrustratedXXZ
