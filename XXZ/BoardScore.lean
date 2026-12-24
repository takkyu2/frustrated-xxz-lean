module

public import XXZ.BoardTrial
public import XXZ.BoardTone

/-!
# Support functions over periodic minimizers with a staggered source
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}


def support (t K : ℝ) (V : State → ℝ) (x : ℝ) :=
  sSup ((fun ω => x*mag ω + V (cellMean 1 ω)) '' {ω | PeriodicMin t K (2*K) 1 ω})

def OnFace (t K : ℝ) (V : State → ℝ) :=
  ContinuousOn V {ω | Minimizes t K (2*K) ω}

theorem mag_bound (h : Local ω) : |mag ω| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_block 1 _).trans ?_)
  apply le_trans _ (block_const 1 (1:ℝ)).le
  apply block_le
  intro i
  rw [norm_smul,Real.norm_eq_abs,color_abs,one_mul]
  exact h.bound _

theorem support_max (hv : OnFace t K V) (x : ℝ) :
    ∃ ω, PeriodicMin t K (2*K) 1 ω ∧ support t K V x = x*mag ω + V (cellMean 1 ω) ∧
      ∀ η, PeriodicMin t K (2*K) 1 η → x*mag η + V (cellMean 1 η) ≤ support t K V x := by
  obtain ⟨ξ,hξ⟩ := ti_exists t K (2*K)
  have hh : ContinuousOn (fun ω => x*mag ω + V (cellMean 1 ω)) {ω | PeriodicMin t K (2*K) 1 ω} :=
    (continuous_const.mul mag_cont).continuousOn.add
      (ContinuousOn.comp hv (continuous_mean 1).continuousOn (fun _ h => h.2))
  obtain ⟨ω,hw,hm⟩ := (compact_min _ _ _ _).exists_isMaxOn ⟨ξ,periodic_of_min hξ 1⟩ hh
  have he : support t K V x = x*mag ω + V (cellMean 1 ω) := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨ω,hw,rfl⟩,?_⟩
    rintro _ ⟨η,hη,rfl⟩
    exact hm hη
  exact ⟨ω,hw,he,fun _ hη => (hm hη).trans_eq he.symm⟩

theorem support_le (hv : OnFace t K V) (h : PeriodicMin t K (2*K) 1 ω) (x : ℝ) :
    x*mag ω + V (cellMean 1 ω) ≤ support t K V x :=
  (support_max hv x).choose_spec.2.2 _ h

theorem support_sub (hv : OnFace t K V) (x y : ℝ) :
    support t K V x - support t K V y ≤ |x-y| := by
  obtain ⟨ω,hw,he,_⟩ := support_max hv x
  have hh := mul_le_mul_of_nonneg_left (mag_bound hw.1.1) (abs_nonneg (x-y))
  rw [← abs_mul,mul_one] at hh
  linarith only [he,support_le hv hw y,(abs_le.mp hh).2]

theorem support_cont (hv : OnFace t K V) : Continuous (support t K V) := by
  suffices LipschitzWith 1 (support t K V) from this.continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  simp only [NNReal.coe_one,one_mul]
  refine abs_le.mpr ⟨?_,support_sub hv _ _⟩
  rw [abs_sub_comm]
  linarith only [support_sub hv y x]

theorem signal_eval (h : PeriodicMin t K (2*K) 1 ω) (hw : Tracks w (cellMean 1 ω))
    (he : w board = mag ω) (b x : ℝ) :
    w (signal b x) = -densityEnergy 0 b (2*b) (cellMean 1 ω) + x*mag ω := by
  rw [signal,map_add,hw.base_eval h.2.1.1.valid.conj,map_smul,he,smul_eq_mul]

theorem support_test (ht : 0 ≤ t) (hk : 2*t < K) (hv : OnFace t K V)
    (h : Listens t K (2*K) V) (b : ℝ) :
    Ray.Envelope (support t K (fun ω => V ω - densityEnergy 0 b (2*b) ω)) := by
  have hc : OnFace t K (fun ω => V ω - densityEnergy 0 b (2*b) ω) :=
    ContinuousOn.sub hv (continuous_densityEnergy ..).continuousOn
  apply h.test ht hk b (support_cont hc)
  · intro x w hw
    obtain ⟨ω,ho,hh,he⟩ := representative hw
    refine ⟨_,ho.2,hh,?_⟩
    rw [signal_eval ho hh he]
    linarith only [support_le hc ho x]
  intro x
  obtain ⟨ω,ho,he,_⟩ := support_max hc x
  obtain ⟨w,hw,hh,he'⟩ := prepared ho
  refine ⟨w,hw,_,ho.2,hh,?_⟩
  rw [signal_eval ho hh he']
  linarith

end Axis

end XY.Square.Pulse
