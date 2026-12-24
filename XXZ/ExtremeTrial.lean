module

public import XXZ.StiffTrial
public import XXZ.IRLimits

/-!
# Lifting the current inequality from a pure amplitude to the full condensate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


open Matrix

variable {T : Generator} {ω η ξ : State} {t K : ℝ}

theorem mid_action (T : Generator) (h : Mid ω η ξ) : Mid (T.action ω) (T.action η) (T.action ξ) := by
  rw [← h.eq,map_add]
  have he (r : ℝ) (v : State) : T.action (r • v) = r • T.action v :=
    map_smul (T.action.restrictScalars ℝ) r v
  rw [he,he]
  intro w
  simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

theorem expense_mid (t K : ℝ) (T : Generator) (h : Mid ω η ξ) :
    expense t K T ω = (expense t K T η + expense t K T ξ)/2 := by
  have he := mid_action T h
  simp only [expense,mid_energy (mid_action T he),currentMean,horizontal,G,corr,
    show ∀ w, T.action ω w = (T.action η w+T.action ξ w)/2 from he,
    show ∀ w, ω w = (η w+ξ w)/2 from h]
  simp [Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

theorem expense_cont (t K : ℝ) (T : Generator) : Continuous (expense t K T) := by
  unfold expense currentMean horizontal G corr
  have h := continuous_densityEnergy t K (2*K)
  fun_prop

theorem cost_bound (ht : 0 < t) (hk : 0 ≤ K) (h : Minimizes t K (2*K) ω)
    (hb : ∀ L, (T.box L)ᴴ = -T.box L) :
    4*t*condensate ω ≤ expense t K T ω := by
  have hz := Instrument.cost_tends (3*Real.sqrt ((2*t+K)/t))
  have hw (L : ℕ) : 4*t*condensate ω - expense t K T ω ≤
      4*t*(3*Real.sqrt ((2*t+K)/t)/(2*((L:ℝ)+3))) := by
    let f := fun v => 4*t*window v (square L) - expense t K T v
    have hc : Continuous f := by
      have := expense_cont t K T
      unfold f window corr
      fun_prop
    have hm (a b c) (he : Mid c a b) : f c = (f a + f b)/2 := by
      unfold f
      rw [window_mid _ he,expense_mid _ _ _ he]
      ring
    obtain ⟨η,hη,hp,he⟩ := peak (min_compact t K (2*K)) h hc hm
    have hx : Extremal t K (2*K) η := ⟨hη,fun _ _ hu hv hh => he _ hu _ hv hh⟩
    have ha := trial_bound ht.le hk hx.1 hb
    rw [← hx.condensed] at ha
    have hn : (square L).Nonempty := Finset.univ_nonempty.map
    unfold f at hp
    linarith only [hp,ha,mul_le_mul_of_nonneg_left (XY.condensate_le h.1 hn)
      (by positivity : 0 ≤ 4*t),mul_le_mul_of_nonneg_left (Instrument.pair_error ht hk hx.1 L)
      (by positivity : 0 ≤ 4*t)]
  have hh := ge_of_tendsto (hz.const_mul (4*t)) (Eventually.of_forall hw)
  linarith

end XY.Square.Dynamic
