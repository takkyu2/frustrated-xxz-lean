module

public import XXZ.BestResponse

/-!
# Positivity for arbitrary real polynomials on the positive half-line
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset

variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

theorem quadratic (hm : p.Monic) (hi : Irreducible p) (hn : p.natDegree = 2) :
    ∃ t b : ℝ, 0 < b ∧ p = (X + C t)^2 + C b := by
  let t := p.coeff 1 / 2
  let b := p.coeff 0 - t^2
  have he : p = (X+C t)^2 + C b := by
    have hh := hm.coeff_natDegree
    rw [hn] at hh
    have hp := p.as_sum_range_C_mul_X_pow
    rw [hn] at hp
    norm_num [sum_range_succ,hh] at hp
    refine hp.trans ?_
    unfold b
    rw [map_sub,map_pow,show C (p.coeff 1) = C t + C t by rw [← map_add]; unfold t; congr 1; ring]
    ring
  refine ⟨t,b,?_,he⟩
  by_contra! hb
  have hs : b = -(Real.sqrt (-b))^2 := by rw [Real.sq_sqrt (by linarith),neg_neg]
  have hf : p = (X+C (t-Real.sqrt (-b)))*(X+C (t+Real.sqrt (-b))) := by
    rw [he,show C b = -(C (Real.sqrt (-b)))^2 from
      (congrArg (C : ℝ →+* P) hs).trans (by simp),map_sub,map_add]
    ring
  rcases hi.isUnit_or_isUnit hf with hu|hu <;>
    exact not_isUnit_of_natDegree_pos _ (by rw [natDegree_X_add_C]; decide) hu

def tiltForm (L : Form) (q : P) := L.comp (LinearMap.mul ℝ P q)

theorem tilt_eval (L : Form) (p q : P) : tiltForm L p q = L (p*q) := rfl

theorem Positive.linear_tilt (h : Positive L) (ha : 0 ≤ a) :
    Positive (tiltForm L (X+C a)) := by
  constructor
  · intro p
    rw [tilt_eval,add_mul,map_add,const_mul]
    exact add_nonneg (h.sx _) (mul_nonneg ha (h.sq _))
  intro p
  rw [tilt_eval,add_mul,map_add,const_mul,← mul_assoc,← pow_two,← mul_pow]
  exact add_nonneg (h.sq _) (mul_nonneg ha (h.sx _))

theorem Positive.quadratic_tilt (h : Positive L) (q : P) (ha : 0 ≤ a) :
    Positive (tiltForm L (q^2+C a)) := by
  constructor
  · intro p
    rw [tilt_eval,add_mul,map_add,const_mul,← mul_pow]
    exact add_nonneg (h.sq _) (mul_nonneg ha (h.sq _))
  intro p
  rw [tilt_eval,add_mul,map_add,const_mul,mul_left_comm,← mul_pow]
  exact add_nonneg (h.sx _) (mul_nonneg ha (h.sx _))

theorem Positive.factor (h : Positive L) (hm : p.Monic) (hi : Irreducible p)
    (hn : ∀ x : ℝ, 0 ≤ x → p.eval x ≠ 0) :
    Positive (tiltForm L p) ∧ ∀ x : ℝ, 0 ≤ x → 0 < p.eval x := by
  have hl := hm.natDegree_pos.mpr hi.ne_one
  have hu := hi.natDegree_le_two
  by_cases he : p.natDegree = 1
  · have hp := hm.eq_X_add_C he
    have hc : 0 < p.coeff 0 := by
      by_contra! hc
      apply hn (-(p.coeff 0)) (neg_nonneg.mpr hc)
      rw [show eval (-(p.coeff 0)) p = eval (-(p.coeff 0)) (X+C (p.coeff 0)) from congrArg _ hp,eval_add,eval_X,eval_C]
      ring
    rw [hp]
    exact ⟨h.linear_tilt hc.le,fun x hx => by rw [eval_add,eval_X,eval_C]; positivity⟩
  obtain ⟨t,b,hb,hp⟩ := quadratic hm hi (by omega)
  rw [hp]
  exact ⟨h.quadratic_tilt _ hb.le,fun x _ => by rw [eval_add,eval_C,eval_pow]; positivity⟩

theorem Positive.strict (h : Positive L) (hp : ∀ x : ℝ, 0 ≤ x → 0 < p.eval x) : 0 ≤ L p := by
  induction p using (measure (fun p : P => p.natDegree)).wf.induction generalizing L with
  | h p ih =>
    by_cases hn : p.natDegree = 0
    · have hc := eq_C_of_natDegree_eq_zero hn
      rw [hc] at hp ⊢
      have hh := hp 0 le_rfl
      rw [eval_C] at hh
      have he := (h.sq 1)
      rw [one_pow] at he
      simpa using (show 0 ≤ L (C (p.coeff 0) * 1) by
        rw [const_mul]; exact mul_nonneg hh.le he)
    obtain ⟨q,hm,hi,s,hs⟩ := exists_monic_irreducible_factor p
      (not_isUnit_of_natDegree_pos _ (Nat.pos_of_ne_zero hn))
    rw [hs] at hp ⊢
    simp only [eval_mul] at hp
    obtain ⟨hq,hx⟩ := h.factor hm hi
      (fun x h => left_ne_zero_of_mul (hp x h).ne')
    have hu (x : ℝ) (hx' : 0 ≤ x) : 0 < s.eval x :=
      pos_of_mul_pos_right (hp x hx') (hx x hx').le
    have hz : s ≠ 0 := fun h => by simpa [h] using hu 0 le_rfl
    refine ih s ?_ hq hu
    change s.natDegree < p.natDegree
    rw [hs,natDegree_mul hm.ne_zero hz]
    exact Nat.lt_add_of_pos_left (hm.natDegree_pos.mpr hi.ne_one)

theorem Positive.nonneg (h : Positive L) (hp : ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x) : 0 ≤ L p := by
  have hh : Tendsto (fun a : ℝ => L p + a * L 1) (𝓝[>] (0:ℝ)) (𝓝 (L p)) := by
    simpa using (tendsto_const_nhds (x := L p)).add
      ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const (L 1))
  apply ge_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with a ha
  have he := h.strict (p := p + C a) (fun x hx => by
    rw [eval_add,eval_C]; exact add_pos_of_nonneg_of_pos (hp x hx) ha)
  rw [← const_mul, mul_one,← map_add]
  exact he

end XY.Square.Spectral
