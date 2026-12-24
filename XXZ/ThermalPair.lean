module

public import XXZ.GenFactor
public import XXZ.Thermal
public import XXZ.Expectation

/-!
# Stability for the full Gibbs trace and all its wordwise limits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper.Generating


open Matrix

variable {X Y : Type} [Fintype Y]

def sweep (f : X → Y) (w : Word X) (z : ℂ) :=
  (w.map fun a => pulse (signed (f a.1) a.2) z).prod

theorem sweep_zero (f : X → Y) (w : Word X) : sweep f w 0 = 1 := by
  induction w with
  | nil => rfl
  | cons a w _ =>
    simp [sweep,pulse]

theorem sweep_line (f : X → Y) (w : Word X) : Line w.length (sweep f w) := by
  induction w with
  | nil => exact Line.const good_one
  | cons a w ih =>
    have hx : Line 1 (pulse (signed (f a.1) a.2)) := by
      simpa using ladder_line (f a.1) a.2 (show (0:ℝ) ≤ 1 by norm_num)
    rw [List.length_cons,add_comm]
    exact hx.mul ih

theorem sweep_gen (f : X → Y) (w : Word X) (z : ℂ) (B C : Op Y) (c : ℂ) :
    gen w z (fun u => (B * wordOp (relabel f u) * C).trace / c) =
      (B * sweep f w z * C).trace / c := by
  induction w generalizing B with
  | nil => rfl
  | cons a w ih =>
    have he : signed (f a.1) a.2 = coeff a • ladder (f a.1) a.2 := by
      unfold coeff signed
      cases a.2 <;> simp
    rw [gen,ih]
    have ht (u : Word X) : wordOp (relabel f (a::u)) = ladder (f a.1) a.2 * wordOp (relabel f u) := rfl
    simp only [ht,← mul_assoc]
    rw [ih (B * ladder (f a.1) a.2)]
    rw [show sweep f (a::w) z = pulse (signed (f a.1) a.2) z * sweep f w z from rfl,he,pulse]
    simp only [mul_add,add_mul,one_mul,Matrix.mul_smul,Matrix.smul_mul,trace_add,
      trace_smul,smul_eq_mul,mul_assoc]
    ring

def tab (f : X → Y) (H : Op Y) : Table X :=
  fun w => (H * wordOp (relabel f w)).trace / H.trace

theorem two_trace (f : X → Y) (w v : Word X) (x y : ℂ) (H : Op Y) :
    two (tab f H) w v x y = (H * sweep f w x * sweep f v y).trace / H.trace := by
  have he (u : Word X) : gen v y (fun t => tab f H (u++t)) =
      (H * wordOp (relabel f u) * sweep f v y).trace / H.trace := by
    simpa only [tab,relabel_append,wordOp_append,mul_one,mul_assoc] using
      sweep_gen f v y (H * wordOp (relabel f u)) 1 H.trace
  simp_rw [two,he]
  exact sweep_gen ..

theorem trace_conj {H : Op Y} (h : Fixed H) : conj H.trace = H.trace := by
  have he : ∀ i, conj (H i i) = H i i := fun i => congrFun (congrFun h i) i
  simp [Matrix.trace,map_sum,he]

theorem fixed_word (v : Word Y) : Fixed (wordOp v) := by
  induction v with
  | nil => exact fixed_one
  | cons a v ih => exact (fixed_ladder ..).mul ih

theorem stable_tab (f : X → Y) {H : Op Y} (hg : Good H) (hr : Fixed H)
    (hn : H.trace ≠ 0) : StableTable (tab f H) := by
  refine ⟨by simp [tab,hn],?_,?_⟩
  · intro w
    apply Complex.conj_eq_iff_im.mp
    rw [tab,map_div₀,trace_conj hr,trace_conj (hr.mul (fixed_word _))]
  intro w v x y hx hy
  rw [two_trace,norm_div]
  have h₁ := ((sweep_line f w).left hg).bound 0 hx
  rw [sweep_zero,mul_one] at h₁
  have h₂ := ((sweep_line f v).left (hg.mul ((sweep_line f w).good x hx.le))).bound 0 hy
  rw [sweep_zero,mul_one] at h₂
  have hu := h₁.trans (mul_le_mul_of_nonneg_left h₂ (spread_nonneg _ _ hx))
  rw [← mul_div_assoc,← mul_div_assoc,one_le_div (norm_pos_iff.mpr hn)]
  exact hu

variable {t K μ β : ℝ}

theorem stable_gibbs (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hb : 0 ≤ β) (μ : ℝ) (L : ℕ)
    (f : X → Cell) : StableTable (fun w => gibbs t K μ β L (relabel f w)) := by
  have he : gapOp t K μ 0 0 L = hamiltonian t K μ L := by simp [gapOp,fieldOp]
  have hh := good_kernel ht hk μ 0 0 L hb
  have hr := (fixed_gap t K μ 0 0 L).kernel β
  rw [he] at hh hr
  have hn : (kernel (hamiltonian t K μ L) β).trace ≠ 0 := by
    rw [kernel,← Complex.ofReal_neg,resolve_exp (hamiltonian_hermitian ..),trace_resolve_one,
      ← Complex.ofReal_sum]
    exact Complex.ofReal_ne_zero.mpr (Finset.sum_pos (fun _ _ => Real.exp_pos _)
      Finset.univ_nonempty).ne'
  have hu := stable_tab (project L ∘ f) hh hr hn
  simp only [gibbs,relabel_comp]
  exact hu

theorem stable_limit {ω : State} (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (f : X → Cell)
    (h : Tendsto (fun p : ℝ × ℕ => gibbs t K μ p.1 p.2) atTop (𝓝 ω)) :
    StableTable (fun w => ω (relabel f w)) := by
  have he : Continuous (fun v : State => fun w => v (relabel f w)) := by fun_prop
  refine closed.mem_of_tendsto ((he.tendsto _).comp h) ?_
  filter_upwards [eventually_ge_atTop ((0:ℝ),(0:ℕ))] with p hp
  exact stable_gibbs ht hk hp.1 μ p.2 f

end XY.Square.Upper.Generating
