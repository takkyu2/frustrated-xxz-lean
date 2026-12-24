module

public import XXZ.StaticProfile

/-!
# The bulk inequality with no regularity or interchange of singular limits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

variable {L : ℕ} {x y z a b s t K : ℝ} {j k n : ℕ}
variable {F : Finset Cell} {u v : Cell} {p : Site L}

variable {S : Site L → ℝ} {f : Cell → ℝ} {r A B : ℝ}

def Realized (f : Cell → ℝ) (A B : ℝ) :=
  ∃ (l : ℕ → ℕ) (u : ℕ → Cell → ℝ) (a b : ℕ → ℝ) (S : ∀ i, Site (l i) → ℝ),
    Tendsto l atTop atTop ∧ Tendsto u atTop (𝓝 f) ∧ Tendsto a atTop (𝓝 A) ∧
    Tendsto b atTop (𝓝 B) ∧ ∀ i, Profile (S i) (u i) (a i) (b i)

theorem fee_nonneg (j n : ℕ) : 0 ≤ fee j n :=
  sum_nonneg fun _ _ => div_nonneg (mul_nonneg (bin_pos _).le (sq_nonneg _)) (by norm_num)

theorem Realized.fixed (h : Realized f A B) (hr : 0 < r) (n : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (hw : ∀ {L} (p : Site L), 1-test F p ≤ C * (1-gamma p)) :
    4*r*(near f - Gram.square f F - C/((n:ℝ)+1)*f 0) ≤
      (r^2+A)*fee 1 n + B*fee 2 n := by
  obtain ⟨l,u,a,b,S,hl,hu,ha,hb,hp⟩ := h
  have h1 := (sum_limit (j:=1) (by decide) n).comp hl
  have h2 := (sum_limit (j:=2) (by decide) n).comp hl
  have hv : Continuous (fun v : Cell → ℝ =>
      4*r*(near v - Gram.square v F - C/((n:ℝ)+1)*v 0)) := by
    unfold near Gram.square Gram.cross
    fun_prop
  exact le_of_tendsto_of_tendsto (hv.continuousAt.tendsto.comp hu)
    (((ha.const_add (r^2)).mul h1).add (hb.mul h2)) (Eventually.of_forall
      fun i => (hp i).estimate hr n hc hw)

theorem Realized.infrared (h : Realized f A B) (hr : 0 < r)
    (ha : A ≤ a) (hb : B ≤ b) (ha' : 0 ≤ a) (hb' : 0 ≤ b) :
    near f - ((r^2+a)*0.489 + b*0.373)/(4*r) ≤ Gram.weight f := by
  apply Gram.weight_bound
  intro F hF
  obtain ⟨C,hc,hw⟩ := window_control hF
  have hh (n : ℕ) :
      4*r*(near f - Gram.square f F - C/((n:ℝ)+1)*f 0) ≤ (r^2+a)*0.489 + b*0.373 := by
    exact (h.fixed hr n hc hw).trans (add_le_add
      (mul_le_mul (by linarith only [ha]) (fees n).1 (fee_nonneg ..) (by positivity))
      (mul_le_mul hb (fees n).2 (fee_nonneg ..) hb'))
  have hd : Tendsto (fun n : ℕ => C/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  have he := le_of_tendsto ((tendsto_const_nhds (x:=near f - Gram.square f F) |>.sub
    (hd.mul_const (f 0))).const_mul (4*r)) (Eventually.of_forall hh)
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  linarith

end Momentum

end XY.Square
