module

public import J1J2.MomentEven

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Moment

open Real

variable {i j n : ℕ}

def correction (c d x : ℝ) := 2*x+c+d/x

def mark (i j : ℕ) (c d : ℝ) (n : ℕ) :=
  (∑ k ∈ range n, evenTerm i j k) + correction c d n * evenTerm i j n

theorem mark_tends (i j : ℕ) (c d : ℝ) :
    Tendsto (mark i j c d) atTop (𝓝 (entry (2*i) (2*j))) := by
  have hb := bin_tends.comp tend_double
  have ht : Tendsto (evenTerm i j) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (even_nonneg i j) (small i j)
  have ht' : Tendsto (fun n : ℕ => (n:ℝ)*evenTerm i j n) atTop (𝓝 0) := by
    have hz := hb.const_mul (2/π)
    rw [mul_zero] at hz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun n => mul_nonneg (by positivity) (even_nonneg i j n)) (small_scaled i j)
  have hd : Tendsto (fun n : ℕ => d/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := (tend_even i j).add (((ht'.const_mul 2).add (ht.const_mul c)).add (hd.mul ht))
  simp only [mul_zero,add_zero] at hh
  apply hh.congr
  intro n
  unfold mark correction
  ring

def diff (i j : ℕ) (c d x : ℝ) :=
  (correction c d x-1)*below i j x - correction c d (x+1)*above i j x

theorem jump (i j n : ℕ) (c d : ℝ) :
    mark i j c d n - mark i j c d (n+1) =
      diff i j c d n * (evenTerm i j n / below i j n) := by
  have hb : 0 < below i j n := by unfold below; positivity
  unfold mark diff
  rw [sum_range_succ,ratio,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem trap {c d e : ℝ} (hl : ∀ x : ℝ, 0 ≤ x → diff i j c d (x+128) ≤ 0)
    (hu : ∀ x : ℝ, 0 ≤ x → 0 ≤ diff i j c e (x+128)) :
    mark i j c d 128 ≤ entry (2*i) (2*j) ∧ entry (2*i) (2*j) ≤ mark i j c e 128 := by
  have hh (m : ℕ) (hm : 128 ≤ m) :
      mark i j c d 128 ≤ mark i j c d m ∧ mark i j c e m ≤ mark i j c e 128 := by
    induction m,hm using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ n hn ih =>
      have hp : 0 ≤ (n:ℝ)-128 := sub_nonneg.mpr (by exact_mod_cast hn)
      have ha := hl _ hp
      have hb := hu _ hp
      rw [sub_add_cancel] at ha hb
      have hn' : 0 ≤ evenTerm i j n / below i j n :=
        div_nonneg (even_nonneg ..) (by unfold below; positivity)
      refine ⟨ih.1.trans (sub_nonpos.mp ?_),le_trans (sub_nonneg.mp ?_) ih.2⟩
      · rw [jump]
        exact mul_nonpos_of_nonpos_of_nonneg ha hn'
      rw [jump]
      exact mul_nonneg hb hn'
  exact ⟨ge_of_tendsto (mark_tends i j c d) ((eventually_ge_atTop 128).mono fun m hm =>
    (hh m hm).1),le_of_tendsto (mark_tends i j c e) ((eventually_ge_atTop 128).mono fun m hm =>
    (hh m hm).2)⟩

end TorusFee.Moment
end FrustratedXXZ
