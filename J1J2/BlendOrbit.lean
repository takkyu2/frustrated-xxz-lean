module

public import J1J2.BlendRow

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Blend

variable {I : Type} [Fintype I] {K g c d e f : ℝ} {ω : State}


theorem third_triple (u : I → ℝ) (F : I → I → I → Row) :
    third u (fun i j k => (tripleSum F i j k).read c d e f) =
      6 * third u (fun i j k => (F i j k).read c d e f) := by
  let G := fun i j k => (pairSum (F i) j k).read c d e f
  have h : third u G = 2*third u (fun i j k => (F i j k).read c d e f) := by
    unfold third G
    simp only [second_pair,avg_mul]
  have h1 := third_cycle u G
  have h2 := third_cycle u (fun i j k => G k i j)
  simp only [tripleSum,Row.read_plus,third_add]
  unfold G at h h1 h2
  linarith only [h,h1,h2]

theorem fourth_orbit (u : I → ℝ) (F : I → I → I → I → Row) :
    fourth u (fun i j k l => (orbitSum F i j k l).read c d e f) =
      24 * fourth u (fun i j k l => (F i j k l).read c d e f) := by
  let G := fun i j k l => (tripleSum (F i) j k l).read c d e f
  have h : fourth u G = 6*fourth u (fun i j k l => (F i j k l).read c d e f) := by
    unfold fourth G
    simp only [third_triple,avg_mul]
  have h1 := fourth_cycle u G
  have h2 := fourth_cycle u (fun i j k l => G l i j k)
  have h3 := fourth_cycle u (fun i j k l => G k l i j)
  simp only [orbitSum,Row.read_plus,fourth_add]
  unfold G at h h1 h2 h3
  linarith only [h,h1,h2,h3]

def Verified (F : I → I → I → I → Row) := ∀ i j k l, (orbitSum F i j k l).ok

instance {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → Row) :
    Decidable (Verified F) := by unfold Verified; infer_instance

theorem Verified.nonneg {u : I → ℝ} (h : Weights u) {F : I → I → I → I → Row}
    (hv : Verified F) (hc : |c| ≤ 1/4) (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) (hf : |f| ≤ 1/4) :
    0 ≤ fourth u (fun i j k l => (F i j k l).read c d e f) := by
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 24)
  rw [← fourth_orbit]
  exact h.nonneg fun i => h.nonneg fun j => h.nonneg fun k => h.nonneg fun l =>
    Row.nonneg (hv i j k l) hc hd he hf

end Blend
end FrustratedXXZ
