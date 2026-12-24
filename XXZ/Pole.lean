module

public import XXZ.GrowthCone
public import XXZ.Accurate

/-!
# The exact rational response of a positive energy functional
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset

variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

variable {N : Form} {T : Average} {f g : Curve} {v : ℝ}


def odd (p : P) : P := X * p.comp (X^2)

def pole (v : ℝ) : Curve := fun x => x/(x^2+v^2)

theorem odd_eval (p : P) (x : ℝ) : (odd p).eval x = x * p.eval (x^2) := by
  simp [odd,eval_comp]

theorem Extends.mono (h : Extends N T) (hf : Modest f) (hg : Modest g)
    (he : ∀ x : ℝ, 0 ≤ x → f x ≤ g x) : T f ≤ T g := by
  have hh := h.nonneg _ (hg.sub hf) (fun x hx => sub_nonneg.mpr (he x hx))
  rwa [map_sub,sub_nonneg] at hh

theorem Extends.one (h : Extends N T) : T 1 = N 1 := by
  simpa only [eval_one] using! (h.agrees 1)

theorem Extends.coord (h : Extends N T) : T id = N X := by
  simpa only [eval_X] using! (h.agrees X)

theorem modest_pole (hv : 0 < v) : Modest (pole v) := by
  refine ⟨X * C (1/v^2),fun x hx => ?_⟩
  rw [eval_mul,eval_X,eval_C,pole,abs_of_nonneg (by positivity),← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left hx (by positivity) (le_add_of_nonneg_left (sq_nonneg _))

structure Realizes (N L : Form) (T : Average) : Prop where
  ext : Extends N T
  link : ∀ p, N (odd p) = L p
  cls : ∃ M R : ℝ, 0 ≤ M ∧ 0 < R ∧ Admissible M R L

theorem pole_difference (p : P) (hv : 0 < v) (x : ℝ) :
    pole v x - (odd (p*(1+remainder (v^2) p))).eval x =
      (odd (remainder (v^2) p ^ 2)).eval x / (x^2+v^2) := by
  simp only [pole,odd_eval,remainder,eval_mul,eval_add,eval_one,eval_pow,eval_sub,eval_X,eval_C]
  field_simp
  ring

theorem Realizes.pole_fit (h : Realizes N L T) (hv : 0 < v) (p : P) :
    Spectral.value L (v^2) p ≤ T (pole v) ∧
      T (pole v) ≤ Spectral.value L (v^2) p + L (remainder (v^2) p^2)/v^2 := by
  let q := odd (p*(1+remainder (v^2) p))
  let u := odd (remainder (v^2) p^2)
  have hu (x : ℝ) (hx : 0 ≤ x) : 0 ≤ u.eval x := by
    dsimp only [u]
    rw [odd_eval,eval_pow]
    positivity
  have hh : T (fun x => q.eval x) ≤ T (pole v) :=
    h.ext.mono (Modest.poly _) (modest_pole hv) fun x hx => by
      rw [← sub_nonneg,pole_difference _ hv]
      exact div_nonneg (hu x hx) (by positivity)
  have ht : T (pole v - fun x => q.eval x) ≤ T ((1/v^2) • (fun x => u.eval x)) := by
    apply h.ext.mono ((modest_pole hv).sub (Modest.poly q)) ((Modest.poly u).scale _)
    intro x hx
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pole_difference _ hv,
      one_div,← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (hu x hx) (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
  rw [map_sub,map_smul,h.ext.agrees,h.ext.agrees,smul_eq_mul,one_div,← div_eq_inv_mul] at ht
  rw [h.ext.agrees] at hh
  dsimp only [u,q] at hh ht
  rw [h.link] at hh
  rw [h.link,h.link] at ht
  rw [value_remainder]
  exact ⟨hh,sub_le_iff_le_add'.mp ht⟩

theorem Realizes.pole_eq (h : Realizes N L T) (hv : 0 < v) :
    T (pole v) = response L (v^2) := by
  obtain ⟨M,R,hm,hr,hL⟩ := h.cls
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨p,hp⟩ := fit hm hr (pow_pos hv 2) (mul_pos he (pow_pos hv 2))
    apply (h.pole_fit hv p).2.trans
    exact add_le_add (hL.pos.lower (by positivity) _)
      ((div_le_iff₀ (by positivity : 0 < v^2)).mpr (hp L hL))
  exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun p => (h.pole_fit hv p).1)

end XY.Square.Spectral
