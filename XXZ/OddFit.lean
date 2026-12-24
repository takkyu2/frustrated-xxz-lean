module

public import XXZ.StrongFilter

/-!
# Odd polynomial approximation in the absence of stationary weight
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset

variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

variable {N : Form} {T : Average} {f g : Curve} {v : ℝ}

def OddFit (T : Average) (f : Curve) :=
  Modest f ∧ ∀ ε : ℝ, 0 < ε → ∃ p : P, T (test (f - model (odd p))) ≤ ε

theorem OddFit.add (ht : Extends N T) (h : OddFit T f) (k : OddFit T g) : OddFit T (f+g) := by
  refine ⟨h.1.add k.1,fun ε he => ?_⟩
  obtain ⟨p,hp⟩ := h.2 (ε/4) (by positivity)
  obtain ⟨q,hq⟩ := k.2 (ε/4) (by positivity)
  refine ⟨p+q,?_⟩
  have hu : T (test (f+g-model (odd (p+q)))) ≤
      T ((2:ℝ) • (test (f-model (odd p)) + test (g-model (odd q)))) := by
    apply ht.mono (((h.1.add k.1).sub (Modest.poly _)).cost)
      ((((h.1.sub (Modest.poly _)).cost).add ((k.1.sub (Modest.poly _)).cost)).scale _)
    intro x hx
    simp only [test,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,odd_eval,eval_add,mul_add,smul_eq_mul]
    linarith only [mul_nonneg (show 0 ≤ 1+x by positivity)
      (sq_nonneg ((f x - x*p.eval (x^2)) - (g x - x*q.eval (x^2))))]
  rw [map_smul,map_add,smul_eq_mul] at hu
  linarith

theorem OddFit.scale (h : OddFit T f) (a : ℝ) : OddFit T (a • f) := by
  refine ⟨h.1.scale _,fun ε he => ?_⟩
  obtain ⟨p,hp⟩ := h.2 (ε/(1+a^2)) (by positivity)
  refine ⟨a • p,?_⟩
  have hh : test (a • f - model (odd (a • p))) = a^2 • test (f-model (odd p)) := by
    funext x
    simp only [test,Pi.smul_apply,Pi.sub_apply,model,odd_eval,eval_smul,smul_eq_mul]
    ring
  rw [hh,map_smul,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left hp (sq_nonneg a)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem Realizes.odd_pole (h : Realizes N L T) (hv : 0 < v) : OddFit T (pole v) := by
  refine ⟨modest_pole hv,fun ε he => ?_⟩
  have hd : 0 < expense v := by unfold expense; positivity
  obtain ⟨M,R,hm,hr,ha⟩ := h.cls
  obtain ⟨p,hp⟩ := fit hm hr (pow_pos hv 2) (div_pos he hd)
  refine ⟨p,?_⟩
  have hh : T (test (pole v - model (odd p))) ≤
      T (expense v • model (odd (remainder (v^2) p ^ 2))) := by
    apply h.ext.mono (((modest_pole hv).sub (Modest.poly _)).cost) ((Modest.poly _).scale _)
    intro x hx
    have hu : pole v x - (odd p).eval x = pole v x * (remainder (v^2) p).eval (x^2) := by
      simp only [pole,odd_eval,remainder,eval_sub,eval_mul,eval_add,eval_one,eval_X,eval_C]
      field_simp
    change (1+x)*(pole v x - (odd p).eval x)^2 ≤ expense v * (odd _).eval x
    rw [hu,mul_pow,← mul_assoc,odd_eval,eval_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pole_charge hx hv) (sq_nonneg _)
  unfold model at hh
  rw [map_smul,h.ext.agrees,h.link,smul_eq_mul] at hh
  exact hh.trans ((le_div_iff₀' hd).mp (hp L ha))

theorem Bank.odd_fit (h : Realizes N L T) (k : Bank f) : OddFit T f := by
  induction k with
  | single hv => exact h.odd_pole hv
  | scale _ _ _ hf => exact hf.scale _
  | add _ _ hf hg => exact OddFit.add h.ext hf hg


theorem Realizes.odd_near (h : Realizes N L T)
    (hz : Tendsto (fun n => T (low n)) atTop (𝓝 0)) (he : 0 < ε) :
    ∃ p, N ((1-odd p)^2) < ε := by
  obtain ⟨n,hn⟩ := (hz.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  obtain ⟨p,hp⟩ := ((high_bank n).odd_fit h).2 (ε/4) (by positivity)
  have hh : test (low n - model (1-odd p)) = test (high n - model (odd p)) := by
    funext x
    simp only [test,model,low,Pi.sub_apply,Pi.one_apply,eval_sub,eval_one]
    ring
  have hd := h.ext.near_size n (1-odd p)
  rw [hh] at hd
  exact ⟨p,by linarith only [hd,hp,hn]⟩


end XY.Square.Spectral
