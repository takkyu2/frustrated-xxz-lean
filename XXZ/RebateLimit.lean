module

public import XXZ.RebateCut

/-!
# Infrared estimate retaining a uniform lower bound for the complementary contribution
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}
  {F : Finset Cell} {f : Cell → ℝ}

def Saved (f : Cell → ℝ) (A B D : ℝ) :=
  ∃ (l : ℕ → ℕ) (u : ℕ → Cell → ℝ) (a b d : ℕ → ℝ) (S : ∀ i, Site (l i) → ℝ),
    Tendsto l atTop atTop ∧ Tendsto u atTop (𝓝 f) ∧ Tendsto a atTop (𝓝 A) ∧
    Tendsto b atTop (𝓝 B) ∧ Tendsto d atTop (𝓝 D) ∧
    ∀ i, Profile (S i) (u i) (a i) (b i) ∧ d i ≤ dark (l i) (S i)

theorem Saved.fixed (h : Saved f A B D) (hr : 0 < r) (n : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (hw : ∀ {L} (p : Site L), 1-test F p ≤ C * (1-gamma p)) :
    4*r*(near f + D - Gram.square f F - C/((n:ℝ)+1)*f 0) ≤
      (r^2+A)*fee 1 n + B*fee 2 n := by
  obtain ⟨l,u,a,b,d,S,hl,hu,ha,hb,hd,hp⟩ := h
  have h1 := (sum_limit (j:=1) (by decide) n).comp hl
  have h2 := (sum_limit (j:=2) (by decide) n).comp hl
  have hv : Continuous (fun v : (Cell → ℝ) × ℝ =>
      4*r*(near v.1 + v.2 - Gram.square v.1 F - C/((n:ℝ)+1)*v.1 0)) := by
    unfold near Gram.square Gram.cross
    fun_prop
  exact le_of_tendsto_of_tendsto (hv.continuousAt.tendsto.comp (hu.prodMk_nhds hd))
    (((ha.const_add (r^2)).mul h1).add (hb.mul h2)) (Eventually.of_forall
      fun i => le_trans (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub (add_le_add le_rfl (hp i).2) le_rfl) le_rfl)
        (by positivity : 0 ≤ 4*r)) ((hp i).1.paid hr n hc hw))

theorem Saved.infrared (h : Saved f A B D) (hr : 0 < r)
    (ha : A ≤ a) (hb : B ≤ b) (ha' : 0 ≤ a) (hb' : 0 ≤ b) :
    near f + D - ((r^2+a)*0.489 + b*0.373)/(4*r) ≤ Gram.weight f := by
  apply Gram.weight_bound
  intro F hF
  obtain ⟨C,hc,hw⟩ := window_control hF
  have hh (n : ℕ) :
      4*r*(near f + D - Gram.square f F - C/((n:ℝ)+1)*f 0) ≤ (r^2+a)*0.489 + b*0.373 := by
    exact (h.fixed hr n hc hw).trans (add_le_add
      (mul_le_mul (by linarith only [ha]) (fees n).1 (fee_nonneg ..) (by positivity))
      (mul_le_mul hb (fees n).2 (fee_nonneg ..) hb'))
  have hd : Tendsto (fun n : ℕ => C/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  have he := le_of_tendsto ((tendsto_const_nhds (x:=near f + D - Gram.square f F) |>.sub
    (hd.mul_const (f 0))).const_mul (4*r)) (Eventually.of_forall hh)
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  linarith

end XY.Square.Momentum
