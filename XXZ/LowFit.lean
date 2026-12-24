module

public import XXZ.LowPass

/-!
# Graph-norm approximation for positive rational filters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset

variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

variable {N : Form} {T : Average} {f g : Curve} {v : ℝ}


def test (f : Curve) : Curve := fun x => (1+x)*(f x)^2

def model (p : P) : Curve := fun x => p.eval x

def Fit (T : Average) (f : Curve) :=
  Modest f ∧ ∀ ε : ℝ, 0 < ε → ∃ p : P, T (test (f - model p)) ≤ ε

theorem Modest.cost (h : Modest f) : Modest (test f) := by
  have hh : Modest id := by simpa using! Modest.poly X
  rw [show test f = ((fun _ => 1) + id) * (f*f) by funext; simp [test,pow_two]]
  exact ((Modest.const 1).add hh).mul (h.mul h)

theorem Fit.add (ht : Extends N T) (h : Fit T f) (k : Fit T g) : Fit T (f+g) := by
  refine ⟨h.1.add k.1,fun ε he => ?_⟩
  obtain ⟨p,hp⟩ := h.2 (ε/4) (by positivity)
  obtain ⟨q,hq⟩ := k.2 (ε/4) (by positivity)
  refine ⟨p+q,?_⟩
  have hu : T (test (f+g-model (p+q))) ≤
      T ((2:ℝ) • (test (f-model p) + test (g-model q))) := by
    apply ht.mono (((h.1.add k.1).sub (Modest.poly _)).cost)
      ((((h.1.sub (Modest.poly _)).cost).add ((k.1.sub (Modest.poly _)).cost)).scale _)
    intro x hx
    simp only [test,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,eval_add,smul_eq_mul]
    linarith only [mul_nonneg (show 0 ≤ 1+x by positivity)
      (sq_nonneg ((f x - p.eval x) - (g x - q.eval x)))]
  rw [map_smul,map_add,smul_eq_mul] at hu
  linarith

theorem Fit.scale (h : Fit T f) (a : ℝ) : Fit T (a • f) := by
  refine ⟨h.1.scale _,fun ε he => ?_⟩
  obtain ⟨p,hp⟩ := h.2 (ε/(1+a^2)) (by positivity)
  refine ⟨a • p,?_⟩
  have hh : test (a • f - model (a • p)) = a^2 • test (f-model p) := by
    funext x
    simp only [test,Pi.smul_apply,Pi.sub_apply,model,eval_smul,smul_eq_mul]
    ring
  rw [hh,map_smul,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left hp (sq_nonneg a)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem Fit.one (T : Average) : Fit T 1 := by
  refine ⟨Modest.const 1,fun ε he => ⟨1,?_⟩⟩
  have hh : test (1-model 1) = 0 := by funext; simp [test,model]
  rw [hh,map_zero]
  exact he.le

def expense (v : ℝ) := (2+1/v^2)/v^2

theorem pole_charge (hx : 0 ≤ a) (hv : 0 < v) :
    (1+a)*(pole v a)^2 ≤ expense v * a := by
  have ha : 0 < a^2+v^2 := by positivity
  have h₀ : (1+a)*a ≤ (2+1/v^2)*(a^2+v^2) := by
    rw [add_mul (2:ℝ),one_div,mul_add (v^2)⁻¹,inv_mul_cancel₀ (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ (v^2)⁻¹ by positivity) (sq_nonneg a),sq_nonneg (a-1)]
  have h₁ := mul_le_mul_of_nonneg_right h₀ (mul_nonneg hx (sq_nonneg v))
  have h₂ := mul_le_mul_of_nonneg_left (show v^2 ≤ a^2+v^2 by nlinarith)
    (show 0 ≤ (2+1/v^2)*(a^2+v^2)*a by positivity)
  rw [pole,div_pow,← mul_div_assoc,expense,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity)
    (by positivity)]
  linarith only [h₁,h₂]

theorem Realizes.fit_pole (h : Realizes N L T) (hv : 0 < v) : Fit T (pole v) := by
  refine ⟨modest_pole hv,fun ε he => ?_⟩
  have hd : 0 < expense v := by unfold expense; positivity
  obtain ⟨M,R,hm,hr,ha⟩ := h.cls
  obtain ⟨p,hp⟩ := fit hm hr (pow_pos hv 2) (div_pos he hd)
  refine ⟨odd p,?_⟩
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

theorem Bank.fit (h : Realizes N L T) (k : Bank f) : Fit T f := by
  induction k with
  | single hv => exact h.fit_pole hv
  | scale _ _ _ hf => exact hf.scale _
  | add _ _ hf hg => exact Fit.add h.ext hf hg

theorem Realizes.fit_low (h : Realizes N L T) (n : ℕ) : Fit T (low n) := by
  simpa only [neg_one_smul,low,sub_eq_add_neg] using Fit.add h.ext (.one _)
    (((high_bank n).fit h).scale (-1))

end XY.Square.Spectral
