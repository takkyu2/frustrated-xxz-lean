module

public import J1J2.Dominate

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix

namespace Sharp

variable {X I : Type} [Fintype X] [Fintype I] {t K : ℝ}

/-- Use r = 1 on axial bonds and r = -1 on diagonal bonds. In the second
case the longitudinal part adds K/2 times a squared difference. -/
def adjusted (t K r : ℝ) (ψ : Wave X) (x y : X) :=
  bare t K ψ x y - t*(px ψ x - px ψ y)^2 -
    K/2*(r*((qz ψ x)^2+(qz ψ y)^2)+2*qz ψ x*qz ψ y)

theorem adjusted_comm (t K r : ℝ) (ψ : Wave X) (x y : X) :
    adjusted t K r ψ x y = adjusted t K r ψ y x := by
  rw [adjusted,adjusted,bare_comm t K ψ x y]
  ring

theorem on_side (d : Cut X I) (r : X → X) (hr : ∀ i, r (d.l i) = d.r i)
    (hl : Function.Involutive r) (t K s : ℝ) (ψ : Wave X) {i j : I} (h : i ≠ j) :
    changePair d (adjusted t K s) ψ r (d.l i) (d.l j) = 0 ∧
    changePair d (adjusted t K s) ψ r (d.r i) (d.r j) = 0 := by
  obtain ⟨b1,b2,b3,b4,_⟩ := d.inside 1 t K ψ h
  have he (k : I) : r (d.r k) = d.l k := by rw [← hr,hl]
  simp only [changePair,Mirror.loss,adjusted,hr,he,b1,b2,b3,b4,d.px_l,d.px_r,d.qz_l,d.qz_r,
    Cut.pack_first,Cut.pack_second,cross_left',cross_right',cross_left,cross_right]
  constructor <;> ring

def adjustedBridge (d : Cut X I) (t K : ℝ) (ψ : Wave X) (i j : I) :=
  adjusted t K 1 ψ (d.l i) (d.r i) + adjusted t K 1 ψ (d.l j) (d.r j) +
  adjusted (-t) K (-1) ψ (d.l i) (d.r j) + adjusted (-t) K (-1) ψ (d.l j) (d.r i)

theorem adjusted_bridge (d : Cut X I) (t K : ℝ) (ψ : Wave X) (i j : I) :
    let A := ladder i true - ladder j true
    let B := spinZ i + spinZ j
    let P := d.pack ψ
    adjustedBridge d t K ψ i j =
      -2*t*(cross P A A - cross P A 1 * cross P 1 A) -
      K*(cross P B B - cross P B 1 * cross P 1 B) := by
  have h1 (P A B : Op I) : cross P (A-B) 1 = cross P A 1 - cross P B 1 := by
    simp [cross,Matrix.sub_mul,trace_sub]
  have h2 (P A B : Op I) : cross P 1 (A-B) = cross P 1 A - cross P 1 B := by
    simp [cross,conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,trace_sub]
  have h3 (P A B : Op I) : cross P (A+B) 1 = cross P A 1 + cross P B 1 := by
    simp [cross,Matrix.add_mul,trace_add]
  have h4 (P A B : Op I) : cross P 1 (A+B) = cross P 1 A + cross P 1 B := by
    simp [cross,conjTranspose_add,Matrix.mul_add,Matrix.add_mul,trace_add]
  simp only [adjustedBridge,adjusted,cut_pair,d.px_l,d.px_r,d.qz_l,d.qz_r,cross_sub,cross_add,
    h1,h2,h3,h4]
  ring

theorem bridge_bound (d : Cut X I) (ht : 0 ≤ t) (hk : 0 ≤ K) (ψ : Wave X) (hm : mass ψ = 1) (i j : I) :
    adjustedBridge d t K (d.first ψ) i j + adjustedBridge d t K (d.second ψ) i j ≤
      2 * adjustedBridge d t K ψ i j := by
  rw [d.mass_pack ψ] at hm
  let A := ladder i true - ladder j true
  have hh := mul_le_mul_of_nonneg_left (reflected_bound _ hm A A) ht
  let B := spinZ i + spinZ j
  have hz := mul_le_mul_of_nonneg_left (reflected_bound _ hm B B) hk
  simp only [adjusted_bridge,Cut.pack_first,Cut.pack_second,
    cross_left',cross_right',cross_left,cross_right]
  unfold A at hh
  unfold B at hz
  linarith only [hh,hz]

theorem adjusted_left (d : Cut X I) (r : X → X) (hr : ∀ i, r (d.l i) = d.r i)
    (hl : Function.Involutive r) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (ψ : Wave X) (hm : mass ψ = 1) (i j : I) :
    changePair d (adjusted t K 1) ψ r (d.l i) (r (d.l i)) +
    changePair d (adjusted t K 1) ψ r (d.l j) (r (d.l j)) +
    changePair d (adjusted (-t) K (-1)) ψ r (d.l i) (r (d.l j)) +
    changePair d (adjusted (-t) K (-1)) ψ r (d.l j) (r (d.l i)) ≤ 0 := by
  have h := bridge_bound d ht hk ψ hm i j
  have rev (k) : r (d.r k) = d.l k := by rw [← hr,hl]
  simp only [changePair,Mirror.loss,hr,rev,
    fun s c φ i j => adjusted_comm s K c φ (d.r i) (d.l j)]
  unfold adjustedBridge at h
  linarith only [h]

theorem adjusted_face (d : Cut X I) (r : X → X) (hr : ∀ i, r (d.l i) = d.r i)
    (hl : Function.Involutive r) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (ψ : Wave X) (hm : mass ψ = 1) (i j : I) (x y : X)
    (hp : (x = d.l i ∧ y = d.l j) ∨ (x = d.r i ∧ y = d.r j)) :
    changePair d (adjusted t K 1) ψ r x (r x) +
    changePair d (adjusted t K 1) ψ r y (r y) +
    changePair d (adjusted (-t) K (-1)) ψ r x (r y) +
    changePair d (adjusted (-t) K (-1)) ψ r y (r x) ≤ 0 := by
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact adjusted_left d r hr hl ht hk ψ hm i j
  rw [← hr,← hr]
  simp only [change_flip d r hl]
  exact adjusted_left d r hr hl ht hk ψ hm i j

end Sharp
end FrustratedXXZ
