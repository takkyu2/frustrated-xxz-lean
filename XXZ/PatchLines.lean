module

public import XXZ.SignMean

/-!
# Local spectral forms reproduced by complete finite sign averages
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r M R ε : ℝ}

def onPatch (G : BulkOp) (p : P) (A : Spot) := aeval ((localD G)^2) p A

theorem onPatch_add (G : BulkOp) (p q : P) (A : Spot) :
    onPatch G (p+q) A = onPatch G p A + onPatch G q A := by
  rw [onPatch,map_add]; rfl

theorem onPatch_sub (G : BulkOp) (p q : P) (A : Spot) :
    onPatch G (p-q) A = onPatch G p A - onPatch G q A := by
  rw [onPatch,map_sub]; rfl

theorem onPatch_mul (G : BulkOp) (p q : P) (A : Spot) :
    onPatch G (p*q) A = onPatch G p (onPatch G q A) := by
  rw [onPatch,map_mul,mul_apply_eq_comp]; rfl

theorem onPatch_one (G : BulkOp) (A : Spot) : onPatch G 1 A = A := by rw [onPatch,map_one]; rfl

theorem onPatch_C (G : BulkOp) (a : ℝ) (A : Spot) :
    onPatch G (C a) A = a • A := by
  rw [onPatch,aeval_C,Algebra.algebraMap_eq_smul_one]; rfl

theorem onPatch_X (G : BulkOp) (A : Spot) : onPatch G X A = localD G (localD G A) := by
  rw [onPatch,aeval_X,sq,mul_apply_eq_comp]

theorem onPatch_power (G : BulkOp) (A : Spot) (k : ℕ) :
    onPatch G (X^k) A = ((localD G)^(2*k)) A := by rw [onPatch,aeval_X_pow,pow_mul]


theorem PatchOp.poly (h : PatchOp A) (t K μ : ℝ) (p : P) :
    PatchOp (onPatch (base t K μ) p A) := by
  induction p using poly_ind with
  | hc a => rw [onPatch_C]; exact h.real _
  | ha p q ih ik => rw [onPatch_add]; exact ih.plus ik
  | hx p ih => rw [onPatch_mul,onPatch_X]; exact (ih.der _ _ _).der _ _ _

theorem spread_poly (G : BulkOp) (p : P) (A : Spot) (f : Mask) :
    applyP G p (spread f A) = spread f (onPatch G p A) := by
  induction p using poly_ind with
  | hc a => rw [onPatch_C,applyP_C,← Complex.coe_smul,← Complex.coe_smul,map_smul]
  | ha p q ih ik => rw [onPatch_add,applyP_add,ih,ik,map_add]
  | hx p ih => rw [onPatch_mul,onPatch_X,applyP_mul,applyP_X,ih,d_spread,d_spread]

def reader (G : BulkOp) (A : Spot) (p : P) :=
  coupled (localD G (onPatch G p A)) (star A)

theorem PatchOp.reader (h : PatchOp A) (t K μ : ℝ) (p : P) :
    PatchOp (reader (base t K μ) A p) :=
  let ha := (h.poly t K μ p).der t K μ
  (ha.times h.adj).sub (h.adj.times ha)

def patchLines (G : BulkOp) (w : Observer) (A : Spot) : Form where
  toFun p := localMean w (reader G A p) / 2
  map_add' := by
    intro p q
    have he : reader G A (p+q) = reader G A p + reader G A q := by
      simp only [reader,onPatch_add,map_add,coupled,add_mul,mul_add]
      abel
    rw [he,map_add,add_div]
  map_smul' := by
    intro r p
    have he : reader G A (r • p) = r • reader G A p := by
      rw [smul_eq_C_mul,reader,onPatch_mul,onPatch_C,map_smul,reader]
      simp [coupled,smul_sub]
    rw [he,map_smul,smul_eq_mul,smul_eq_mul,mul_div_assoc]
    rfl

theorem patchLines_eq (G : BulkOp) (w : Observer) (A : Spot) (p : P) :
    patchLines G w A p = localMean w (reader G A p) / 2 := rfl

theorem PatchOp.matching (h : PatchOp A) (t K μ : ℝ) (p : P) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Mask),
      0 < (Fintype.card ι : ℝ) ∧ (∀ i, SmallMask (f i)) ∧
      ∀ w : Observer, (∑ i, lines (base t K μ) w (spread (f i) A) p) =
        (Fintype.card ι : ℝ)*patchLines (base t K μ) w A p := by
  obtain ⟨s,hs⟩ := ((h.poly t K μ p).der t K μ).separate h.adj
  choose c hc using coloring s
  have hh : Unmixed c (localD (base t K μ) (onPatch (base t K μ) p A)) (star A) :=
    fun L i j he hn => hs L i j (hc L i j he hn)
  refine ⟨Tint s → Bool,inferInstance,signs c,by positivity,signs_small c,fun w => ?_⟩
  simp only [lines_eq,spread_poly,d_spread,spread_adj,← sum_div,← map_sum,hh.cancellation,
    map_smul,smul_eq_mul,mul_div_assoc]
  rfl

end XY.Square.Pulse
