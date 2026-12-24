module

public import XXZ.Expectation

/-!
# Real transfers, source evolution and upper-half-plane ladder pulses
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper

open Disk NormedSpace Finset
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] {A B : Op X} {ψ : Wave X}

def bar : Op X →+* Op X := (starRingEnd ℂ).mapMatrix
def Fixed (A : Op X) := bar A = A
def Plain (ψ : Wave X) := ∀ σ, conj (ψ σ) = ψ σ

omit [Fintype X] in
theorem plain_modulus (ψ : Wave X) : Plain (modulus ψ) := by simp [Plain,modulus]

theorem fixed_ladder (i : X) (b : Bool) : Fixed (ladder i b) := by
  ext σ τ
  change conj (ladder i b σ τ) = _
  simp [ladder]

theorem fixed_one : Fixed (1 : Op X) := map_one bar

theorem Fixed.add (ha : Fixed A) (hb : Fixed B) : Fixed (A+B) :=
  (map_add bar _ _).trans (congrArg₂ (·+·) ha hb)

theorem Fixed.sub (ha : Fixed A) (hb : Fixed B) : Fixed (A-B) :=
  (map_sub bar _ _).trans (congrArg₂ (·-·) ha hb)

theorem Fixed.mul (ha : Fixed A) (hb : Fixed B) : Fixed (A*B) :=
  (map_mul bar _ _).trans (congrArg₂ (·*·) ha hb)

theorem Fixed.smul (ha : Fixed A) {c : ℂ} (hc : conj c = c) : Fixed (c • A) := by
  ext σ τ
  have hh : conj (A σ τ) = A σ τ := congrArg (fun P : Op X => P σ τ) ha
  change conj (c*A σ τ) = c*A σ τ
  rw [map_mul,hh,hc]

theorem Fixed.sum {ι : Type} (s : Finset ι) {f : ι → Op X} (hf : ∀ i ∈ s, Fixed (f i)) :
    Fixed (∑ i ∈ s, f i) :=
  (map_sum bar _ _).trans (sum_congr rfl hf)

theorem Fixed.exp (ha : Fixed A) : Fixed (exp A) := by
  have hc : Continuous (bar (X := X)) := by
    apply continuous_matrix
    intro i j
    exact Complex.continuous_conj.comp (continuous_apply_apply i j)
  exact (map_exp bar hc _).trans (congrArg _ ha)

theorem Fixed.kernel (ha : Fixed A) (s : ℝ) : Fixed (Upper.kernel A s) :=
  (ha.smul (by simp)).exp

theorem Fixed.real (ha : Fixed A) (hp : Plain ψ) : (ev ψ A).im = 0 := by
  have hh (σ τ) : conj (A σ τ) = A σ τ := congrArg (fun P : Op X => P σ τ) ha
  rw [← Complex.conj_eq_iff_im]
  simp only [ev,Matrix.mulVec,dotProduct,map_sum,map_mul,hh,hp _]

theorem fixed_hop (i j : X) : Fixed (hop i j) := (fixed_ladder _ _).mul (fixed_ladder _ _)

theorem fixed_gap (t K μ h E : ℝ) (L : ℕ) : Fixed (gapOp t K μ h E L) := by
  unfold gapOp fieldOp hamiltonian interaction XY.transverse bond densityBond
  simp only [hop_adj,ladder_adj]
  refine Fixed.sub (Fixed.sub (Fixed.add ?_ ?_) ?_) (fixed_one.smul (by simp))
  · apply Fixed.sum
    intro i _
    exact Fixed.sub ((Fixed.sum _ fun _ _ => (fixed_hop ..).add (fixed_hop ..)).smul
      (by simp)) ((fixed_hop ..).smul (by simp))
  · apply Fixed.smul _ (by simp)
    exact Fixed.sum _ fun _ _ => Fixed.sum _ fun _ _ => (fixed_hop ..).mul (fixed_hop ..)
  · apply Fixed.smul _ (by simp)
    exact (Fixed.sum _ fun _ _ => (fixed_ladder ..).add (fixed_ladder ..))

theorem exp_nil {A : Op X} (ha : A * A = 0) : exp A = 1 + A := by
  simp only [exp_eq_tsum ℂ]
  rw [tsum_eq_sum (s := range 2)]
  · simp [sum_range_succ]
  · intro n hn
    have hn' : 2 ≤ n := not_lt.mp (mt mem_range.mpr hn)
    have hh : A ^ n = 0 := pow_eq_zero_of_le hn' (by rw [pow_two,ha])
    simp [hh]

def pulse (B : Op X) (z : ℂ) : Op X := 1 + z • B
def signed (i : X) (b : Bool) : Op X := if b then -ladder i true else ladder i false
def skew (i : X) : Op X := signed i false + signed i true

theorem pulse_deg (A : Op X) : Entries 1 (pulse A) := by
  intro i j
  simp only [pulse,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact (Deg.linear _ (A i j)).congr (fun z => by rw [mul_comm])

theorem fixed_signed (i : X) (b : Bool) : Fixed (signed i b) := by
  cases b
  · exact fixed_ladder _ _
  · change bar (-ladder i true) = _
    rw [map_neg,show bar (ladder i true) = _ from fixed_ladder ..]
    rfl

theorem ladder_line (i : X) (b : Bool) {s : ℝ} (hs : 0 ≤ s) :
    Line 1 (pulse ((s:ℂ) • signed i b)) := by
  refine ⟨pulse_deg _,?_⟩
  intro z hz
  have hn : (z • ((s:ℂ) • signed i b)) * (z • ((s:ℂ) • signed i b)) = 0 := by
    cases b <;> simp [signed,ladder_nilpotent]
  rw [pulse,← exp_nil hn]
  refine ⟨?_,isUnit_exp _⟩
  rw [basis_exp,smul_smul]
  apply Generates.exp
  cases b
  · apply destroy_gen
    simpa using mul_nonneg hz hs
  · simp only [signed,ite_true,smul_neg,← neg_smul]
    apply create_gen
    simpa using mul_nonneg hz hs

end XY.Square.Upper
