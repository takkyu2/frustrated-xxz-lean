module

public import XXZ.Drive

/-!
# Analytic support for finite positive-frequency modulations of either sign
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r M R ε : ℝ}

variable {V U : State → ℝ} {d : Bool}

def score (t K μ : ℝ) (V : State → ℝ) (x : ℝ) :=
  sSup ((fun ω => x*ordinate ω + V ω) '' {ω | Minimizes t K μ ω})

theorem ordinate_cont : Continuous ordinate := by unfold ordinate; fun_prop

theorem ordinate_bound (h : Local ω) : |ordinate ω| ≤ 2 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact (norm_sub_le _ _).trans ((add_le_add (h.bound _) (h.bound _)).trans_eq (by norm_num))

theorem score_max (hv : ContinuousOn V {ω | Minimizes t K μ ω}) (x : ℝ) :
    ∃ ω, Minimizes t K μ ω ∧ score t K μ V x = x * ordinate ω + V ω ∧
      ∀ η, Minimizes t K μ η → x * ordinate η + V η ≤ score t K μ V x := by
  obtain ⟨ω,hw,hm⟩ := (min_compact t K μ).exists_isMaxOn (ti_exists t K μ)
    ((continuous_const.mul ordinate_cont).continuousOn.add hv :
      ContinuousOn (fun ω => x * ordinate ω + V ω) _)
  have he : score t K μ V x = x*ordinate ω + V ω := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨ω,hw,rfl⟩,?_⟩
    rintro _ ⟨η,hη,rfl⟩
    exact hm hη
  exact ⟨ω,hw,he,fun _ hη => (hm hη).trans_eq he.symm⟩

theorem score_le (hv : ContinuousOn V {ω | Minimizes t K μ ω})
    (h : Minimizes t K μ ω) (x : ℝ) : x*ordinate ω + V ω ≤ score t K μ V x :=
  (score_max hv x).choose_spec.2.2 _ h

theorem score_sub (hv : ContinuousOn V {ω | Minimizes t K μ ω}) (x y : ℝ) :
    score t K μ V x - score t K μ V y ≤ 2*|x-y| := by
  obtain ⟨ω,hω,he,_⟩ := score_max hv x
  have hh := mul_le_mul_of_nonneg_left (ordinate_bound hω.1.1) (abs_nonneg (x-y))
  rw [← abs_mul] at hh
  linarith only [he,score_le hv hω y,(abs_le.mp hh).2]

theorem score_cont (hv : ContinuousOn V {ω | Minimizes t K μ ω}) :
    Continuous (score t K μ V) := by
  suffices LipschitzWith 2 (score t K μ V) from this.continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  push_cast
  refine abs_le.mpr ⟨?_,score_sub hv _ _⟩
  rw [abs_sub_comm]
  linarith only [score_sub hv y x]

structure Score (t K μ : ℝ) (V : State → ℝ) : Prop where
  cont : ContinuousOn V {ω | Minimizes t K μ ω}
  plays : Plays t K μ V

theorem Drive.score (h : Drive d A) (t K μ : ℝ) (hv : 0 < r) :
    Score t K μ (fun ω => (if d then 1 else (-1:ℝ)) * reply t K μ A r ω) :=
  ⟨continuousOn_const.mul (reply_cont h.patch _ _ _ hv),h.plays _ _ _ hv⟩

namespace Score

theorem zero (t K μ : ℝ) : Score t K μ (fun _ => 0) :=
  ⟨continuousOn_const,Plays.zero _ _ _⟩

theorem add (h : Score t K μ V) (k : Score t K μ U) :
    Score t K μ (fun ω => V ω + U ω) := ⟨h.cont.add k.cont,h.plays.add k.plays⟩

theorem scale (h : Score t K μ V) (ha : 0 ≤ a) :
    Score t K μ (fun ω => a*V ω) := ⟨continuousOn_const.mul h.cont,h.plays.scale ha⟩

theorem sum {ι : Type} {F : ι → State → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Score t K μ (F i)) : Score t K μ (fun ω => ∑ i ∈ s, F i ω) :=
  ⟨continuousOn_finsetSum s (fun i hi => (h i hi).cont),Plays.sum s (fun i hi => (h i hi).plays)⟩

theorem test (h : Score t K μ V) (hs : Stays t K a b) (c : ℝ) :
    Ray.Envelope (score t K μ (fun ω => V ω - densityEnergy a b c ω)) := by
  have hv := h.cont.sub (continuous_densityEnergy a b c).continuousOn
  refine plays_test (c := c) hs (score_cont hv) ?_ h.plays
  intro x
  obtain ⟨ω,hω,he,hh⟩ := score_max hv x
  constructor
  · intro η hη
    exact le_trans (by dsimp; exact le_of_eq (by ring)) (hh η hη)
  exact ⟨ω,hω,he.trans (by dsimp; ring)⟩

end Score

end XY.Square.Pulse
