module

public import XXZ.Secants

/-!
# A variational inequality for skew generators in any half-filled minimizer
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


open Switch Matrix
variable {L : ℕ} {T : Generator} {ω : State} {t K r : ℝ}

def diam (t : ℝ) (ω : State) := 4*t*G ω - 2*t*‖amplitude ω‖^2
def trial (ω : State) (L : ℕ) (T : Generator) := motion (sampleBox ω L) T

theorem finite_trial (ht : 0 ≤ t) (hk : 0 ≤ K) (h : TI ω) (hL : Even (L+3))
    (hb : (T.box L)ᴴ = -T.box L) (hr : 0 < r)
    (he : excess t K (2*K) ω L + 6*t/((L:ℝ)+3) ≤ r^3) :
    ∃ u v : ℝ, |u| ≤ r ∧ |v| ≤ r ∧
      0 ≤ (1+r^2)*(densityEnergy t K (2*K) (T.action (T.action (trial ω L T u))) + 2*r) +
        4*currentMean t (T.action (trial ω L T v)) + diam t (trial ω L T r) +
        diam t (trial ω L T (-r)) := by
  have hm := sampleBox_mem h.1 L
  obtain ⟨u,hu,hu'⟩ := energy_central hb (sampleBox ω L) t K (2*K) hr
  obtain ⟨v,hv,hv'⟩ := current_central hb (sampleBox ω L) t hr
  refine ⟨u,v,hu,hv,?_⟩
  rw [motion_zero (uniform ω L) hm] at hu'
  change _ + _ - 2*densityEnergy _ _ _ (approx ω L) = _ at hu'
  have hp := motion_work ht hk hL hb hm r
  have hn := motion_work ht hk hL hb hm (-r)
  unfold work at hp hn
  unfold trial diam
  unfold excess at he
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < r^2)
  linarith only [hp,hn,congrArg ((1+r^2)*·) hu',congrArg (2*r*·) hv',
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+r^2)]

theorem exhaust_trial (t : ℝ) (h : Minimizes t K (2*K) ω) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ ∀ n, Even (N n+3) ∧
      excess t K (2*K) ω (N n) + 6*t/((N n:ℝ)+3) ≤ (r n)^3 := by
  have hs : Tendsto (fun L : ℕ => 6*t/((L:ℝ)+3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
  have hu : Tendsto (fun i : ℕ => 2*i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => by show i ≤ 2*i+1; omega) tendsto_id
  have he (n) : ∃ L : ℕ, n ≤ L ∧ Even (L+3) ∧
      excess t K (2*K) ω L + 6*t/((L:ℝ)+3) ≤ (r n)^3 := by
    obtain ⟨i,hn,hi⟩ := ((hu.eventually (eventually_ge_atTop n)).and
      (((excess_zero h).add hs).comp hu |>.eventually (gt_mem_nhds
        (show 0+0 < (r n)^3 by rw [add_zero]; exact pow_pos (hr n) _)))).exists
    exact ⟨2*i+1,hn,⟨i+2,by omega⟩,hi.le⟩
  choose N hN hv using he
  exact ⟨N,tendsto_atTop_mono hN tendsto_id,hv⟩

def expense (t K : ℝ) (T : Generator) (ω : State) :=
  densityEnergy t K (2*K) (T.action (T.action ω)) + 4*currentMean t (T.action ω) + 8*t*G ω

theorem trial_bound (ht : 0 ≤ t) (hk : 0 ≤ K) (h : Minimizes t K (2*K) ω)
    (hb : ∀ L, (T.box L)ᴴ = -T.box L) :
    4*t*‖amplitude ω‖^2 ≤ expense t K T ω := by
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  have hz : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N,hN,hh⟩ := exhaust_trial t h hr
  choose u v hu hv he using fun n => finite_trial ht hk h.1 (hh n).1 (hb _) (hr n) (hh n).2
  have h₁ := motion_limit T hb h.1 hN (squeeze_zero_norm (f:=u) (by simpa using hu) hz)
  have h₂ := motion_limit T hb h.1 hN (squeeze_zero_norm (f:=v) (by simpa using hv) hz)
  have hd : Continuous (diam t) := by unfold diam G corr amplitude; fun_prop
  have hc : Continuous (currentMean t) := by unfold currentMean horizontal corr; fun_prop
  have ha := T.action.continuous
  have hf := (continuous_densityEnergy t K (2*K)).comp (ha.comp ha)
  have h₃ := hd.continuousAt.tendsto.comp (motion_limit T hb h.1 hN hz)
  have h₄ := hd.continuousAt.tendsto.comp (motion_limit T hb h.1 hN (by simpa using hz.neg :
    Tendsto (fun n => -r n) atTop (𝓝 0)))
  have h₅ := (hc.comp ha).continuousAt.tendsto.comp h₂
  have h₆ := hf.continuousAt.tendsto.comp h₁
  have hj := ge_of_tendsto (((((hz.pow 2).const_add 1).mul (h₆.add (hz.const_mul 2))).add
    (h₅.const_mul 4)).add h₃ |>.add h₄) (Eventually.of_forall he)
  simp only [Function.comp_apply,diam] at hj
  unfold expense
  linarith only [hj]

end XY.Square.Dynamic
