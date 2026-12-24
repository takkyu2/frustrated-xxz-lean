module

public import XXZ.ScaleRead

/-!
# Convergence of local matrix elements after a joint readout
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}

variable {a : Series t K μ η} {F : ℕ → Spot}
variable {ι : Type} [Fintype ι] {u : κ → Waves a} {r : ℝ}

open Coins
variable {D : ℝ}
variable {s : Scale κ C}

theorem column_error (q : Box t K μ) (v : κ → Wave (Site q.L)) (r : ℝ)
    (hr : r^2 * ∑ j, mass (v j) ≤ 1) (w : Word (Site q.L)) :
    |(family (installed q r v) w).re - (pureMoments q.v w).re| ≤ 2*(r^2 * ∑ j, mass (v j)) := by
  have he :
      (family (installed q r v) w).re - (pureMoments q.v w).re =
        r^2 * ∑ j, ((pureMoments (v j) w).re - mass (v j)*(pureMoments q.v w).re) := by
    simp only [family,Finset.sum_apply,Fintype.sum_option,installed,pureMoments,ev_scale,Complex.real_smul,
      Complex.add_re,Complex.re_sum,Complex.re_ofReal_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      sq_sqrt (sub_nonneg.mpr hr),← mul_sum,sum_sub_distrib,← sum_mul]
    ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _),mul_left_comm 2,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro j _
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (mass_nonneg _),two_mul]
  exact add_le_add ((Complex.abs_re_le_norm _).trans (moment_bound ..))
    (mul_le_of_le_one_right (mass_nonneg _)
      ((Complex.abs_re_le_norm _).trans ((moment_bound ..).trans_eq q.unit)))

theorem transfer_limit {f g h : ℕ × ℕ → ℝ} (hg : Tendsto g iter (𝓝 D))
    (hh : Tendsto h iter (𝓝 0)) (he : ∀ p, |f p - g p| ≤ h p) :
    Tendsto f iter (𝓝 D) := by
  have hz : Tendsto (fun p => f p - g p) iter (𝓝 (0:ℝ)) :=
    squeeze_zero_norm (fun p => by rw [Real.norm_eq_abs]; exact he p) hh
  simpa only [sub_add_cancel,zero_add] using hz.add hg

theorem Bundle.word (hu : Bundle a u C) (s : Scale κ C) (w : Word Cell) :
    Tendsto (fun p => (family (columns s u p)
      (relabel (project (a.p p.2).L) w)).re) iter (𝓝 (η w).re) := by
  have hl := (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_pi_nhds.mp a.tends w)).comp iter_i
  have ht := (s.tends.const_mul 2).comp iter_R
  rw [mul_zero] at ht
  apply transfer_limit (g := fun p => ((a.p p.2).state w).re)
    (h := fun p => 2 * budget κ C (s.r p.1)) hl ht
  intro p
  have hh := hu.cost (s.r p.1) p.2
  exact (column_error _ _ _ (hh.trans ((s.small _).trans (by norm_num)))
    (relabel (project (a.p p.2).L) w)).trans (mul_le_mul_of_nonneg_left hh (by norm_num))

theorem shift_limit {f g : ℕ × ℕ → ℝ} (hg : Tendsto g iter (𝓝 D))
    (he : ∀ k, Tendsto (fun i => f (k,i) - g (k,i)) atTop (𝓝 0)) :
    Tendsto f iter (𝓝 D) := by
  have ht : Tendsto (fun p => f p - g p) iter (𝓝 0) :=
    tendsto_iter (g := fun _ => 0) he tendsto_const_nhds
  simpa only [sub_add_cancel,zero_add] using ht.add hg

def pos (a : Series t K μ η) (p : ℕ × ℕ) := project (a.p p.2).L

theorem Regular.pair (hs : Regular a u s) (hu : Bundle a u C) (x y : Cell) :
    Tendsto (fun p => XY.pair (family (tests s u p)) (pos a p x) (pos a p y))
      iter (𝓝 (XY.pair η x y)) := by
  apply shift_limit (g := fun p => XY.pair (family (columns s u p)) (pos a p x) (pos a p y))
  · exact hu.word s [(x,true),(y,false)]
  intro k
  have hh := ((hs k).swap x y).const_mul (rate κ (s.n k))
  rw [mul_zero] at hh
  exact squeeze_zero_norm (fun i => by
    rw [Real.norm_eq_abs]
    exact report_pair (hu.columns_unit s (k,i)) _ _ _) hh

theorem Bundle.joint (hu : Bundle a u C) (s : Scale κ C) (x y : Cell) :
    Tendsto (fun p => Square.joint (family (tests s u p)) (pos a p x) (pos a p y))
      iter (𝓝 (Square.joint η x y)) := by
  apply (hu.word s [(x,true),(x,false),(y,true),(y,false)]).congr
  intro p
  exact (report_joint (hu.columns_unit s p) _ _ _).symm


end XY.Square.Selection
