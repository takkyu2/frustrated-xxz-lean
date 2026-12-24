module

public import J1J2.DiamondFacet

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Blend

variable {I : Type} [Fintype I] {K g c d e f : ℝ} {ω : State}


def avg (u f : I → ℝ) := ∑ i, u i * f i

structure Weights (u : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ u i
  one : ∑ i, u i = 1

variable {u : I → ℝ}

theorem avg_add (u f g : I → ℝ) :
    avg u (fun i => f i+g i) = avg u f + avg u g := by simp [avg,mul_add,sum_add_distrib]

theorem avg_mul (u f : I → ℝ) (x : ℝ) : avg u (fun i => x*f i) = x * avg u f := by
  simp only [avg,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Weights.const (h : Weights u) (a : ℝ) : avg u (fun _ => a) = a := by
  simp only [avg,← Finset.sum_mul,h.one,one_mul]

theorem Weights.nonneg (h : Weights u) {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ avg u f :=
  sum_nonneg fun i _ => mul_nonneg (h.pos i) (hf i)

theorem Weights.neg (h : Weights u) {f : I → ℝ} (hf : ∀ i, f i < 0) : avg u f < 0 := by
  have hq : ∃ i, 0 < u i := by
    by_contra! he
    have hl := sum_nonpos (s:=univ) (fun i _ => he i)
    linarith only [hl,h.one]
  obtain ⟨k,hk⟩ := hq
  exact sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (h.pos i) (hf i).le)
    ⟨k,mem_univ _,mul_neg_of_pos_of_neg hk (hf k)⟩

theorem avg_swap (u : I → ℝ) (F : I → I → ℝ) :
    avg u (fun i => avg u (F i)) = avg u (fun j => avg u (fun i => F i j)) := by
  simp only [avg,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def second (u : I → ℝ) (F : I → I → ℝ) := avg u fun i => avg u (F i)
def third (u : I → ℝ) (F : I → I → I → ℝ) := avg u fun i => second u (F i)
def fourth (u : I → ℝ) (F : I → I → I → I → ℝ) := avg u fun i => third u (F i)

theorem third_cycle (u : I → ℝ) (F : I → I → I → ℝ) :
    third u F = third u (fun i j k => F k i j) := by
  unfold third second
  rw [avg_swap u (fun i j => avg u fun k => F i j k)]
  exact congrArg _ (funext fun i => avg_swap u (fun j k => F j i k))

theorem fourth_cycle (u : I → ℝ) (F : I → I → I → I → ℝ) :
    fourth u F = fourth u (fun i j k l => F l i j k) := by
  unfold fourth third
  rw [avg_swap u (fun i j => second u fun k l => F i j k l)]
  exact congrArg _ (funext fun i => third_cycle u (fun j k l => F j i k l))

end Blend
end FrustratedXXZ
