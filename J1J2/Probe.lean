module

public import J1J2.Eigen

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix
open scoped ComplexOrder

variable {X I : Type} [Fintype X] [Fintype I] {t K g : ℝ}
  {d : Cut X I} {ψ : Wave X} {v : Wave I}

/-- Test the coefficient matrix of Fψ in a vector of the reflected half. -/
def probe (d : Cut X I) (ψ : Wave X) (v : Wave I) (F : Op X) :=
  (ev v (d.pack (F *ᵥ ψ))).re

theorem probe_add (d : Cut X I) (ψ : Wave X) (v : Wave I) (F G : Op X) :
    probe d ψ v (F + G) = probe d ψ v F + probe d ψ v G := by
  unfold probe
  rw [add_mulVec]
  change (ev v (d.pack (F *ᵥ ψ) + d.pack (G *ᵥ ψ))).re = _
  rw [ev_add,Complex.add_re]

theorem probe_smul (d : Cut X I) (ψ : Wave X) (v : Wave I) (c : ℝ) (F : Op X) :
    probe d ψ v ((c:ℂ) • F) = c * probe d ψ v F := by
  unfold probe
  rw [smul_mulVec]
  change (ev v ((c:ℂ) • d.pack (F *ᵥ ψ))).re = _
  rw [ev_smul,Complex.re_ofReal_mul]

omit [Fintype X] [Fintype I] in
theorem pack_sum {ι : Type} (d : Cut X I) (s : Finset ι) (φ : ι → Wave X) :
    d.pack (∑ i ∈ s, φ i) = ∑ i ∈ s, d.pack (φ i) := by
  ext a b
  simp only [Cut.pack,of_apply,Finset.sum_apply,Matrix.sum_apply]

theorem probe_sum {ι : Type} (d : Cut X I) (ψ : Wave X) (v : Wave I)
    (s : Finset ι) (F : ι → Op X) :
    probe d ψ v (∑ i ∈ s, F i) = ∑ i ∈ s, probe d ψ v (F i) := by
  simp only [probe,sum_mulVec,pack_sum,ev_sum,Complex.re_sum]

theorem probe_eigen {F : Op X} {c : ℂ}
    (h : F *ᵥ ψ = c • ψ) (hv : d.pack ψ *ᵥ v = 0) : probe d ψ v F = 0 := by
  rw [probe,h]
  change (ev v (c • d.pack ψ)).re = _
  simp [ev,smul_mulVec,hv]

theorem probe_left {F : Op X} {A : Op I}
    (ha : d.Acting F A 1) (hv : d.pack ψ *ᵥ v = 0) : probe d ψ v F = 0 := by
  rw [probe,ha,conjTranspose_one,mul_one]
  simp [ev,← mulVec_mulVec,hv]

theorem probe_right {F : Op X} {B : Op I}
    (ha : d.Acting F 1 B) (hp : (d.pack ψ).PosSemidef)
    (hv : d.pack ψ *ᵥ v = 0) : probe d ψ v F = 0 := by
  rw [probe,ha,one_mul,← Complex.conj_re (ev _ _),← ev_adjoint,conjTranspose_mul,hp.isHermitian.eq]
  simp [ev,← mulVec_mulVec,hv]

theorem probe_edge (d : Cut X I) (ψ : Wave X) (v : Wave I) (t K : ℝ) (x y : X) :
    probe d ψ v (edgeH t K x y) =
      -t*(probe d ψ v (hop x y)+probe d ψ v (hop y x)) +
        K*probe d ψ v (spinZ x * spinZ y) := by
  rw [edgeH_eq,← Complex.ofReal_neg,probe_add,probe_smul,probe_smul,probe_add]

theorem probe_ll (hv : d.pack ψ *ᵥ v = 0) (t K : ℝ) (i j : I) :
    probe d ψ v (edgeH t K (d.l i) (d.l j)) = 0 := by
  rw [probe_edge,probe_left (d.act_hl i j) hv,probe_left (d.act_hl j i) hv,
    probe_left (d.act_zzl i j) hv]
  ring

theorem probe_rr (hp : (d.pack ψ).PosSemidef) (hv : d.pack ψ *ᵥ v = 0)
    (t K : ℝ) {i j : I} (hn : i ≠ j) :
    probe d ψ v (edgeH t K (d.r i) (d.r j)) = 0 := by
  rw [probe_edge,probe_right (d.act_hr hn) hp hv,probe_right (d.act_hr hn.symm) hp hv,
    probe_right (d.act_zzr i j) hp hv]
  ring

def testPair (D : Op I) (v : Wave I) (A B : Op I) := (ev v (A * D * Bᴴ)).re

theorem testPair_eq (D : Op I) (v : Wave I) (A : Op I) :
    testPair D v A A = (ev (Aᴴ *ᵥ v) D).re := by
  change (star v ⬝ᵥ (A * D * Aᴴ) *ᵥ v).re =
    (star (Aᴴ *ᵥ v) ⬝ᵥ D *ᵥ (Aᴴ *ᵥ v)).re
  rw [star_mulVec,conjTranspose_conjTranspose,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec]

theorem testPair_nn {D : Op I} (hp : D.PosSemidef) (v : Wave I) (A : Op I) :
    0 ≤ testPair D v A A := by
  rw [testPair_eq]
  exact (hp.dotProduct_mulVec_nonneg (Aᴴ *ᵥ v)).1

theorem testPair_sub (D : Op I) (v : Wave I) (A B : Op I) :
    testPair D v (A-B) (A-B) = testPair D v A A - testPair D v A B -
      testPair D v B A + testPair D v B B := by
  simp only [testPair,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,ev_sub,Complex.sub_re]
  ring

theorem testPair_add (D : Op I) (v : Wave I) (A B : Op I) :
    testPair D v (A+B) (A+B) = testPair D v A A + testPair D v A B +
      testPair D v B A + testPair D v B B := by
  simp only [testPair,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,ev_add,Complex.add_re]
  ring

end FrustratedXXZ
