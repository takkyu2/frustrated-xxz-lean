module

public import XXZ.RotorCost

/-!
# Simultaneous polynomial inversion on a whole factorial moment class
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset

variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

def remainder (r : ℝ) (p : P) := 1 - (X+C r)*p

theorem improve (hm : 0 ≤ M) (hr : 0 < R) (hc : 0 < c) (hC : 8*c^2*(4*R) ≤ 1)
    (hv : 0 < r) (ht : 0 < a) (hp : p.eval (-r) = 1)
    (hb : ∀ L : Form, Admissible M R L → L (p^2) ≤ a) :
    ∃ q : P, q.eval (-r) = 1 ∧
      ∀ L : Form, Admissible M R L → L (q^2) ≤ a/(1+r*c^2/4) := by
  let y := 1+r*c^2/4
  have hy : 1 < y := by unfold y; exact lt_add_of_pos_right _ (by positivity)
  have h₀ : 0 < y := by linarith
  obtain ⟨D,hd,h⟩ := adjusted hm hr (p^2)
  have hlim : Tendsto (fun n : ℕ => D/n * 2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := D)).div_atTop
      tendsto_natCast_atTop_atTop).mul_const (2:ℝ)
  obtain ⟨n,hn,hh⟩ := ((eventually_ge_atTop 2).and
    (hlim.eventually (gt_mem_nhds (show 0 < a*y-a by nlinarith)))).exists
  let u := (rotor (c/n) n).1
  let b := u.eval (-r)
  have hu : y ≤ b := amplify hc hv hn
  have hpos := h₀.trans_le hu
  refine ⟨C b⁻¹ * (p*u),?_,?_⟩
  · rw [eval_mul,eval_mul,eval_C,hp,one_mul]
    exact inv_mul_cancel₀ hpos.ne'
  intro L hL
  have hh' : L ((p*u)^2) ≤ a*y :=
    ((rotor_bound hL n (c/n) p).trans
      (nearby hd (by positivity) hC (h _ hL) n)).trans
        (by change D / ↑n * 2 < a*y-a at hh; linarith [hb L hL])
  rw [mul_pow,← map_pow,const_mul,inv_pow,← div_eq_inv_mul]
  change _ ≤ a / y
  exact (div_le_iff₀ (by positivity : 0 < b^2)).mpr (hh'.trans (by
    rw [div_mul_eq_mul_div,le_div_iff₀ h₀,mul_assoc,← sq]
    gcongr))

theorem fit (hm : 0 ≤ M) (hr : 0 < R) (hv : 0 < r) (he : 0 < ε) :
    ∃ p : P, ∀ L : Form, Admissible M R L → L (remainder r p ^ 2) ≤ ε := by
  let c := Real.sqrt (1/(32*R))
  have hc : 0 < c := by unfold c; positivity
  have hC : 8*c^2*(4*R) ≤ 1 := by
    unfold c
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  let y := 1+r*c^2/4
  have hy : 1 < y := by unfold y; exact lt_add_of_pos_right _ (by positivity)
  have h₀ : 0 < y := by linarith
  have ha (k : ℕ) : ∃ q : P, q.eval (-r) = 1 ∧ ∀ L : Form, Admissible M R L →
      L (q^2) ≤ (M+1)/y^k := by
    induction k with
    | zero =>
      refine ⟨1,by simp,fun L hL => ?_⟩
      have hh := hL.moments 0
      simp at hh ⊢
      linarith [(le_abs_self _).trans hh]
    | succ k ih =>
      obtain ⟨p,hp,h⟩ := ih
      rw [pow_succ,← div_div]
      exact improve hm hr hc hC hv (by positivity) hp h
  obtain ⟨k,hk⟩ := ((tendsto_const_nhds (x := M+1)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt hy) |>.eventually (gt_mem_nhds he)).exists
  obtain ⟨q,hq,h⟩ := ha k
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr
    (by simp [Polynomial.IsRoot,hq] : (1-q).IsRoot (-r))
  rw [map_neg,sub_neg_eq_add] at hp
  exact ⟨p,fun L hL => by rw [remainder,← hp,sub_sub_cancel]; exact (h L hL).trans (le_of_lt hk)⟩

end XY.Square.Spectral
