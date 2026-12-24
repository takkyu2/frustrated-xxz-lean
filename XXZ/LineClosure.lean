module

public import XXZ.LineFit

/-!
# Resolvent recovery from the limiting polynomial variational estimates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


open Jet
variable {S : ℕ → Lines} {M R ν C P A : ℝ}

theorem drift_limit {u ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hu : ∀ᶠ i in atTop, |u i| ≤ ε i*(1+C)/2) : Tendsto u atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (show Tendsto (fun i => ε i*(1+C)/2) atTop (𝓝 0) by
    simpa using (he.mul_const (1+C)).div_const 2)
  simpa only [Real.norm_eq_abs] using hu

theorem fit_limit {ε : ℕ → ℝ} (hν : 0 < ν) (hm : 0 ≤ M) (hr : 1 ≤ R)
    (hc : 0 ≤ C) (hs : ∀ i, (S i).Controlled M R)
    (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ n, 0 < ε n) (p : ℕ → Coeff)
    (hl : ∀ i, loss (S i) ν (p i) ≤ C) (hf : ∀ i, Fit (S i) ν (p i) (ε i) i) :
    Tendsto (fun i => loss (S i) ν (p i)) atTop (𝓝 0) := by
  have h0 : 0 < R := by linarith
  have hmom (n : ℕ) (hn : Odd n) :
      Tendsto (fun i => (part (S i) ν (p i) true).moment n -
        (part (S i) ν (p i) false).moment n) atTop (𝓝 0) := by
    obtain ⟨k,rfl⟩ := hn
    simp only [part_moment]
    apply drift_limit (C := M*grow R (2*(2*k+1)+1) + ν^2*(M*grow R (2*(2*k)+1))) he
    filter_upwards [eventually_ge_atTop k] with i hi
    exact ((hf i).2 k hi).trans
      (by gcongr; exact (hp i).le; exact slope_cap (hs i) k)
  have hd : Tendsto (fun i => drift (S i) ν (p i) (p i)) atTop (𝓝 0) := by
    apply drift_limit (C := 2*C + 2*((ν^2)⁻¹ * (M * grow R 1))) he
    filter_upwards with i
    refine (hf i).1.trans ?_
    have hh := slope_bound hν (S i) (p i)
    have := hp i
    gcongr
    exact hh.trans (by gcongr; exact hl i; exact response_cap hν (hs i))
  have hq := Lines.response_match (A := fun i => part (S i) ν (p i) true)
    (B := fun i => part (S i) ν (p i) false)
    (M := (C + (1+ν^2)*M*(2*R))/2) (R := 4*R) (by positivity) (by positivity) hν
    (fun i => part_control hν hr hm (hs i) _ _ (hl i))
    (fun i => part_control hν hr hm (hs i) _ _ (hl i)) hmom
  have hx := hq.sub hd
  simp only [part_response,← loss_drift hν,sub_zero] at hx
  exact hx

theorem resolvent_bound (hν : 0 < ν) (hm : 0 ≤ M) (hr : 0 < R)
    (hs : ∀ i, (S i).Controlled M R)
    (hp : Tendsto (fun i => (S i).response ν) atTop (𝓝 P))
    (hu : ∀ p : Coeff, ∃ a ≤ A, Tendsto (fun i => reward (S i) ν p) atTop (𝓝 a)) :
    P ≤ A := by
  choose v hv he using hu
  let a p := P-v p
  let b := sInf (Set.range a)
  have ha (p : Coeff) : Tendsto (fun i => loss (S i) ν p) atTop (𝓝 (a p)) := by
    simp only [loss_eq hν]
    exact hp.sub (he p)
  have hl : P - A ≤ b := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨p,rfl⟩
    exact sub_le_sub_left (hv p) P
  have hb (p : Coeff) : b ≤ a p := by
    apply csInf_le _ (Set.mem_range_self _)
    refine ⟨P-A,?_⟩
    rintro _ ⟨q,rfl⟩
    exact sub_le_sub_left (hv q) P
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he' (n) : 0 < ε n := by unfold ε; positivity
  have hc (n : ℕ) : ∃ p i, b-(ε n)^2 ≤ loss (S i) ν p ∧ loss (S i) ν p ≤ |b|+1 ∧
      Fit (S i) ν p (ε n) n := by
    obtain ⟨_,⟨p,rfl⟩,hh⟩ := exists_lt_of_csInf_lt (Set.range_nonempty a)
      (show b < b+(ε n)^2/2 by nlinarith [he' n])
    obtain ⟨i,h₁,h₂,h₃⟩ := (approximate hν ha hb hh (he' n) n).exists
    have hn : ε n ≤ 1 := by unfold ε; exact div_le_one_of_le₀ (by simp) (by positivity)
    exact ⟨p,i,h₁,by nlinarith [he' n,le_abs_self b],h₃⟩
  choose p j hj hl' hf using hc
  have hh := fit_limit (S := fun n => S (j n)) (M := M) (R := R+1) hν hm (by linarith)
    (by positivity : 0 ≤ |b|+1) (fun i n hn =>
      (hs _ _ hn).trans (mul_le_mul_of_nonneg_left (grow_mono hr.le (by linarith) n) hm))
    hε he' p hl' hf
  have hz := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (hε.pow 2)) hh
    (Eventually.of_forall hj)
  norm_num at hz
  linarith

end XY.Square.Dynamic
