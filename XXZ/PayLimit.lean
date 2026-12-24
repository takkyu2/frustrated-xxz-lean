module

public import XXZ.Payoff

/-!
# Passing the trial cost to arbitrary vanishing-field representatives
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


open Expansion
variable {t K μ ν P : ℝ} {ω : State}

theorem power_continuous (t K μ : ℝ) (n : ℕ)
    {f : ℝ × State → State} (hf : Continuous f) :
    Continuous (fun z : ℝ × State => (Generator.powers
      (Generator.base (field t K μ z.1)) (Generator.base (Expansion.flux t false)) n).action
        (f z)) := by
  have hc := (field_continuous t K μ).comp (continuous_fst (X:=ℝ) (Y:=State))
  induction n generalizing f with
  | zero => exact continuous_layer continuous_const hf
  | succ n ih =>
    simp only [Generator.powers,Generator.bracket,sub_apply,ContinuousLinearMap.comp_apply]
    exact (ih (continuous_layer hc hf)).sub (continuous_layer hc (ih hf))

theorem driver_continuous (t K μ : ℝ) (p : Coeff) {f : ℝ × State → State} (hf : Continuous f) :
    Continuous (fun z : ℝ × State => (driver t K μ z.1 p).action (f z)) := by
  simp only [driver,Generator.combine,sum_apply,smul_apply]
  exact continuous_finsetSum _ fun k _ => (power_continuous t K μ (2*k+1) hf).const_smul ((2*p k:ℝ):ℂ)

def evaluation (t K : ℝ) (p : Coeff) (z : ℝ × State) :=
  let T := driver t K (2*K) z.1 p
  expense t K T z.2 - 2*z.1*(amplitude (T.action (T.action z.2))).re

theorem evaluation_continuous (t K : ℝ) (p : Coeff) : Continuous (evaluation t K p) := by
  have h₁ := driver_continuous t K (2*K) p continuous_snd
  have h₂ := driver_continuous t K (2*K) p h₁
  have he := (continuous_densityEnergy t K (2*K)).comp h₂
  have ha := Complex.continuous_re.comp (continuous_amplitude.comp h₂)
  have hc : Continuous (currentMean t) := by unfold currentMean horizontal corr; fun_prop
  have hg : Continuous G := by unfold G corr; fun_prop
  exact ((he.add ((hc.comp h₁).const_mul 4)).add ((hg.comp continuous_snd).const_mul (8*t))).sub
    ((continuous_fst.const_mul 2).mul ha)

theorem reward_read (b : ProbeBox t K (2*K)) (p : Coeff) (ν : ℝ) :
    reward (b.lines false) ν p = t*G b.state - evaluation t K p (b.h,b.state)/8 -
      ν^2*massTerm (b.lines false) p := by
  rw [reward_eq]
  simp only [evaluation,expense,ProbeBox.lines,ProbeBox.state]
  have he := drag_read b.ground b.uniform p
  dsimp only at he
  linarith only [he,gain_read b.ground b.uniform p]

theorem response_lower {b : ℕ → ProbeBox t K (2*K)} (ht : 0 < t) (hk : 0 ≤ K)
    (hν : 0 < ν) (hb : Exhausts b) (hw : Tendsto (fun n => (b n).state) atTop (𝓝 ω))
    (hp : Tendsto (fun n => ((b n).lines false).response ν) atTop (𝓝 P)) :
    t * condensate ω ≤ 2*t*G ω - 2*P := by
  have hB := Expansion.B_pos t K (2*K)
  have hm : Matches b ω := ⟨hb,fun w _ => tendsto_pi_nhds.mp hw w⟩
  have hh : P ≤ t*G ω - t*condensate ω/2 := by
    apply resolvent_bound hν _ _ (fun n => (b n).controlled false) hp
    · intro p
      obtain ⟨x,hx,he⟩ := penalty_limit hm p
      have hh := (evaluation_continuous t K p).continuousAt.tendsto.comp
        (hb.vanishes.prodMk_nhds hw)
      refine ⟨t*G ω - evaluation t K p (0,ω)/8 - ν^2*x,?_,?_⟩
      · have hu := cost_bound ht hk (hb.minimizes hw) (driver_skew t K (2*K) 0 p)
        simp only [evaluation,mul_zero,zero_mul,sub_zero]
        linarith only [hu,mul_nonneg (sq_nonneg ν) hx]
      · simp only [reward_read]
        exact ((hm.axis.const_mul t).sub (hh.div_const 8)).sub (he.const_mul (ν^2))
    · positivity
    · positivity
  linarith

end XY.Square.Dynamic
