module

public import XXZ.VariationRate

/-!
# Resolvent polynomials for cosine and sine perturbations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

open Polynomial Spectral

variable {G A : BulkOp} {w : Observer} {ν : ℝ} {p q : P}

def cosine (G A : BulkOp) (ν : ℝ) (p : P) : Tone :=
  let B := applyP G p A
  let E := applyP G (remainder (ν^2) p) A
  ⟨ν,A,0,comm G B,(-ν) • B - ν⁻¹ • E,ν⁻¹ • comm G E⟩

def sine (G A : BulkOp) (ν : ℝ) (p : P) : Tone :=
  let B := applyP G p A
  let E := applyP G (remainder (ν^2) p) A
  ⟨ν,0,A,ν • B,comm G B,E⟩

theorem applyP_neg (G A : BulkOp) (p : P) :
    applyP G p (-A) = -applyP G p A := by rw [applyP,map_neg]; rfl

theorem res_expand (G A : BulkOp) (ν : ℝ) (p : P) :
    applyP G (remainder (ν^2) p) A =
      A - (comm G (comm G (applyP G p A)) + ν^2 • applyP G p A) := by
  rw [remainder,applyP_sub,applyP_one,applyP_mul,applyP_add,applyP_X,applyP_C]

theorem cos_valid (hg : LocalSum G) (hs : star G = G) (ha : LocalSum A) (hx : star A = A)
    (hv : 0 < ν) (p : P) : (cosine G A ν p).Valid G := by
  have hp := hg.poly ha p
  have he := hg.poly ha (remainder (ν^2) p)
  have hh (q) : star (applyP G q A) = applyP G q A := by rw [applyP_star hs,hx]
  refine ⟨hv,ha,LocalSum.zero,hg.commute hp,(hp.real _).sub (he.real _),
    (hg.commute he).real _,hx,?_,?_,?_,?_,?_,?_⟩
  · simp [cosine]
  · simp only [cosine,comm_star hs,hh]
  · simp only [cosine,star_sub,star_smul,star_trivial,hh]
  · simp only [cosine,star_smul,star_trivial,comm_star hs,hh,smul_neg]
  · simp only [cosine,smul_sub,smul_smul,mul_inv_cancel₀ hv.ne',one_smul,res_expand]
    module
  simp only [cosine,map_sub,map_smul]
  module

theorem sin_valid (hg : LocalSum G) (hs : star G = G) (ha : LocalSum A) (hy : star A = -A)
    (hv : 0 < ν) (p : P) : (sine G A ν p).Valid G := by
  have hp := hg.poly ha p
  have he := hg.poly ha (remainder (ν^2) p)
  have hh (q) : star (applyP G q A) = -applyP G q A := by
    rw [applyP_star hs,hy,applyP_neg]
  refine ⟨hv,LocalSum.zero,ha,hp.real _,hg.commute hp,he,?_,hy,?_,?_,?_,?_,?_⟩
  · simp [sine]
  · simp only [sine,star_smul,star_trivial,hh,smul_neg]
  · simp only [sine,comm_star hs,hh,map_neg,neg_neg]
  · exact hh _
  · simp [sine]
  simp only [sine,res_expand]
  module

theorem fine_scale (G A : BulkOp) (a : ℝ) : fine G (a • A) = a^2 • fine G A := by
  simp only [fine,br_scale,br_scale']
  module

theorem cos_fine (hw : Passive G w) (ha : LocalSum A) (hx : star A = A)
    (ν : ℝ) (p : P) : w (fine G (cosine G A ν p).R) =
      lines G w A (X * remainder (ν^2) p ^ 2) / ν^2 := by
  have hh : star (comm G (applyP G (remainder (ν^2) p) A)) =
      -comm G (applyP G (remainder (ν^2) p) A) := by rw [comm_star hw.self,applyP_star hw.self,hx]
  rw [cosine,fine_scale,map_smul,smul_eq_mul,fine_lines _ _ hh,
    hw.form_der (hw.source.poly ha _),mul_one,hw.form_filter ha,inv_pow,div_eq_inv_mul]

theorem sin_fine (hw : Passive G w) (ha : LocalSum A) (hy : star A = -A)
    (ν : ℝ) (p : P) : w (fine G (sine G A ν p).R) =
      lines G w A (remainder (ν^2) p ^ 2) := by
  have hh : star (applyP G (remainder (ν^2) p) A) =
      -applyP G (remainder (ν^2) p) A := by rw [applyP_star hw.self,hy,applyP_neg]
  rw [sine,fine_lines _ _ hh,hw.form_filter ha,one_mul]

end XY.Square.Pulse
