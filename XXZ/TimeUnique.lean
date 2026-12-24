module

public import XXZ.WordTime

/-!
# Uniqueness by the convergent short-time expansion and continuation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Time

open Expansion Finset Set Matrix
open scoped Matrix.Norms.L2Operator

variable {t K μ h E r s y z R D : ℝ} {ω η : State} {u v w : Word Cell}
  {c d : Weights} {F G : ℝ → State} {P Q : TableFlow}

theorem picard (hf : Solution c F) (hg : Solution c G) (hc : Within D c) (hd : 0 < D)
    (hs : 0 ≤ s) (h0 : F s = G s) (n : ℕ) (m : ℕ)
    (hw : w.length ≤ 4*m) (hy : s ≤ y) :
    ‖F y w - G y w‖ ≤ error D (y-s) m n := by
  induction n generalizing m y w with
  | zero =>
    simp only [error,pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
    exact (norm_sub_le ..).trans (by linarith [hf.small w y (hs.trans hy),hg.small w y (hs.trans hy)])
  | succ n ih =>
    let f (x : ℝ) := F x w - G x w
    let g (x : ℝ) := -Expansion.layer c (F x) w - -Expansion.layer c (G x) w
    have hv (x) (hx : 0 ≤ x) : HasDerivWithinAt f (g x) (Ici 0) x :=
      (hf.deriv w x hx).sub (hg.deriv w x hx)
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := f) (f' := g) (a := s) (b := y)
      (fun x hx => ((hv x (hs.trans hx.1)).mono (show Icc s y ⊆ Ici 0 from fun _ hz => hs.trans hz.1)).continuousWithinAt)
      (fun x hx => (hv x (hs.trans hx.1)).mono (Ici_subset_Ici.mpr (hs.trans hx.1)))
      (B := fun x => error D (x-s) m (n+1))
      (by simp [error,f,h0]) (derivative D s m n) ?_ (right_mem_Icc.mpr hy)
    intro x hx
    have hx' := sub_nonneg.mpr hx.1
    have he : 0 ≤ error D (x-s) (m+1) n := by unfold error; positivity
    rw [show g x = -(Expansion.layer c (F x-G x) w) from by rw [layer_sub]; unfold g; abel,norm_neg]
    refine (hc.layer_bound he w ?_).trans ?_
    · intro v hv
      exact ih (m+1) (w := v) (by omega) hx.1
    have ha : (w.length:ℝ) ≤ 4*((m:ℝ)+1) := by exact_mod_cast (by omega : w.length ≤ 4*(m+1))
    gcongr

theorem short (hf : Solution c F) (hg : Solution c G) (hc : Within D c) (hd : 0 < D)
    (hs : 0 ≤ s) (h0 : F s = G s) (hy : s ≤ y) (hr : 64*D*(y-s) < 1) : F y = G y := by
  funext w
  have hn := sub_nonneg.mpr hy
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul
    (2*(2:ℝ)^w.length)
  rw [mul_zero] at hu
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto' hu
  intro n
  refine (picard hf hg hc hd hs h0 n w.length (w := w) (by omega) hy).trans ?_
  have hh : ((w.length+n).choose n : ℝ) ≤ 2^(w.length+n) := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  refine (show error D (y-s) w.length n ≤ 2*2^(w.length+n)*(32*D)^n*(y-s)^n by
    unfold error; gcongr).trans_eq ?_
  rw [pow_add,mul_pow (64*D),show (64:ℝ)*D = 2*(32*D) by ring,mul_pow 2]
  ring

theorem unique (hf : Solution c F) (hg : Solution c G) (hc : Within D c) (hd : 0 < D)
    (h0 : F 0 = G 0) (hy : 0 ≤ y) : F y = G y := by
  let δ := (128*D)⁻¹
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (y/δ)
  have he (n : ℕ) : F (min y (n*δ)) = G (min y (n*δ)) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_mul,min_eq_right hy] using h0
    | succ n ih =>
      have hn : n*δ ≤ ((n+1:ℕ):ℝ)*δ := by push_cast; linarith
      apply short hf hg hc hd (le_min hy (by positivity)) ih (min_le_min_left y hn)
      have hl : min y (((n+1:ℕ):ℝ)*δ) - min y (n*δ) ≤ δ := by
        push_cast
        rw [sub_le_iff_le_add,← min_add_add_left]
        exact le_min (le_trans (min_le_left ..) (by linarith))
          ((min_le_right ..).trans_eq (by ring))
      exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 64*D)).trans_lt
        (by unfold δ; field_simp; linarith)
  simpa only [min_eq_left ((div_lt_iff₀ hp).mp hk).le] using he k

theorem euclidean_unique (hf : Euclidean t K μ ω P) (hg : Euclidean t K μ ω Q)
    (u : Word Cell) (hs : 0 ≤ s) : P u s = Q u s :=
  unique (eqn hf u) (eqn hg u) (field_within _ _ _ ⟨le_rfl,zero_le_one⟩)
    (B_pos ..) (funext fun v => (hf.1 u v).trans (hg.1 u v).symm) hs

end Time

end XY.Square
