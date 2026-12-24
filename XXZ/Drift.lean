module

public import XXZ.Frame

/-!
# Comparing the drift of the expansion rate with a unitary conjugate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} {A B : Op X} {a b : ℝ} {d e : ℕ}


def herm (A : Op X) := (1/2:ℝ) • (A + Aᴴ)
def drift [Fintype X] (A : Op X) := herm A + adOp A (herm A)

theorem herm_h (A : Op X) : (herm A).IsHermitian := by
  simp [IsHermitian,herm,add_comm,conjTranspose_smul]

theorem herm_add (A B : Op X) : herm (A+B) = herm A + herm B := by
  simp only [herm,conjTranspose_add,smul_add]
  abel

theorem herm_sub (A B : Op X) : herm (A-B) = herm A - herm B := by
  simp only [herm,conjTranspose_sub,smul_add,smul_sub]
  abel

theorem herm_scale (s : ℝ) (A : Op X) : herm (s • A) = s • herm A := by
  simp only [herm,conjTranspose_smul,star_trivial,smul_add,smul_comm (1/2:ℝ) s]

theorem herm_self (ha : A.IsHermitian) : herm A = A := by
  rw [herm,ha.eq,← two_smul ℝ,smul_smul]
  norm_num

theorem herm_zero (ha : Aᴴ = -A) : herm A = 0 := by simp [herm,ha]

variable {ι : Type} {v : Scale ι} {A B : v.Family} {n m : ℕ}


theorem Sized.congr (h : Sized v n A) (he : ∀ i, A i = B i) : Sized v n B := funext he ▸ h

theorem Sized.add (h : Sized v n A) (k : Sized v n B) : Sized v n (fun i => A i + B i) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,k⟩ := k
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,k] with i hi ki
  rw [add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add hi ki)

theorem Soft.sym (h : Soft v n A) : Soft v n (fun i => herm (A i)) :=
  (h.add h.adj).real _

theorem drift_tame {E J : v.Family} (h : Soft v 0 A)
    (hj : Soft v 0 J) (he : Soft v 3 E) (hs : ∀ i, herm (J i + A i) = J i) :
    Sized v 3 (fun i => drift (J i + A i + E i) - J i - adOp (A i) (J i)) := by
  have hk := he.sym
  have ht := ((hj.add h).add (he.relax (by decide : 0 ≤ 3))).ad hk
  refine ((hk.bound.add ht).add (he.ad hj)).congr fun i => ?_
  rw [drift,herm_add,hs]
  unfold adOp
  noncomm_ring

theorem drift_estimate {G C R T E : v.Family}
    (hg : Tight v 0 G) (hc : Tight v 2 C) (hr : Tight v 1 R) (ht : Tight v 2 T)
    (he : Soft v 3 E) (hs : ∀ i, herm (G i + C i + (R i + T i)) = G i + C i) :
    Sized v 3 (fun i => drift (G i + C i + (R i + T i) + E i) -
      exp (R i+T i) * (G i+C i) * exp (-(R i+T i)) +
      (1/2:ℝ) • adOp (R i) (adOp (R i) (G i))) := by
  have hj := hg.add (hc.relax (by decide : 0 ≤ 2))
  have ha := hr.add (ht.relax (by decide : 1 ≤ 2))
  have h₁ := drift_tame (ha.soften.relax (by decide)) hj.soften he hs
  have h₂ := (ha.conjugate hj).neg.bound
  have h₃ : Tight v 3 (fun i => adOp (R i) (adOp (R i) (G i)) -
      adOp (R i+T i) (adOp (R i+T i) (G i+C i))) := by
    refine ((((ht.ad (ha.ad hj)).add (hr.ad (ht.ad hj))).add
      ((hr.ad (hr.ad hc)).relax (by decide))).neg).congr fun i => ?_
    unfold adOp
    noncomm_ring
  refine ((h₁.add h₂).add (h₃.soften.real (1/2)).bound).congr fun i => ?_
  rw [smul_sub]
  abel

end XY.Square.Pulse
