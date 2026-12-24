module

public import XXZ.StepCone

/-!
# Analytic comparison with static shifts parallel to the isotropic boundary
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

def Parallel (t K μ : ℝ) (V : State → ℝ) :=
  ∃ (a c r : ℝ) (U : State → ℝ), Score t K μ U ∧
    ∀ ω, Minimizes t K μ ω → V ω = U ω - densityEnergy a (2*a) c ω + r

def Down (t K μ : ℝ) := Closure t K μ false (Parallel t K μ)
def Can (t K μ : ℝ) := Closure t K μ true (Down t K μ)

theorem parallel_conic (t K μ : ℝ) : Conic (Parallel t K μ) := by
  constructor
  · rintro V U ⟨a,c,r,F,hf,he⟩ ⟨b,d,s,G,hg,hh⟩
    refine ⟨a+b,c+d,r+s,_,hf.add hg,fun ω hw => ?_⟩
    simp only [he ω hw,hh ω hw]
    unfold densityEnergy
    ring
  rintro V b ⟨a,c,r,F,hf,he⟩ hb
  refine ⟨b*a,b*c,b*r,_,hf.scale hb,fun ω hw => ?_⟩
  simp only [he ω hw]
  unfold densityEnergy
  ring

theorem Parallel.cont (h : Parallel t K μ V) :
    ContinuousOn V {ω | Minimizes t K μ ω} := by
  obtain ⟨a,c,r,F,hf,he⟩ := h
  exact ((hf.cont.sub (continuous_densityEnergy a (2*a) c).continuousOn).add
    continuousOn_const).congr (fun ω hw => he ω hw)

theorem Parallel.support (h : Parallel t K μ V)
    (ht : 0 < t) (hk : K ≤ 2*t) (hl : -2*t < K) :
    Ray.Envelope (score t K μ V) := by
  have hc := h.cont
  obtain ⟨a,c,r,F,hf,he⟩ := h
  let U := fun ω => F ω - densityEnergy a (2*a) c ω
  have hu : ContinuousOn U {ω | Minimizes t K μ ω} :=
    hf.cont.sub (continuous_densityEnergy ..).continuousOn
  have hv : score t K μ V = fun x => score t K μ U x + r := by
    funext x
    obtain ⟨ω,hw,hω,_⟩ := score_max hc x
    obtain ⟨η,hη,hη',_⟩ := score_max hu x
    refine le_antisymm ?_ ?_
    · rw [hω,he ω hw,← add_assoc]
      exact add_le_add (score_le hu hw x) le_rfl
    have h := score_le hc hη x
    rw [he η hη,← add_assoc] at h
    rwa [hη']
  rw [hv]
  exact offset_envelope (hf.test (inside ht hk hl a) c) r

theorem Can.support (h : Can t K μ V) (ht : 0 < t) (hk : K ≤ 2*t) (hl : -2*t < K) :
    Ray.Envelope (score t K μ V) :=
  Closure.rises h (fun _ h => h.1)
    (fun _ h => Closure.falls h (fun _ h => h.cont) (fun _ h => h.support ht hk hl))

namespace Can

theorem intro (h : Parallel t K μ V) : Can t K μ V :=
  let hb := Bounded.cont h.cont
  Closure.base (Closure.base h hb) hb

theorem shift (t K μ a c r : ℝ) :
    Can t K μ (fun ω => -densityEnergy a (2*a) c ω + r) :=
  intro ⟨a,c,r,_,Score.zero _ _ _,fun _ _ => by rw [zero_sub]⟩

theorem constant (t K μ c : ℝ) : Can t K μ (fun _ => c) :=
  intro ⟨0,0,c,_,Score.zero _ _ _,fun _ _ => by simp [densityEnergy]⟩

theorem conic (t K μ : ℝ) : Conic (Can t K μ) :=
  ((parallel_conic t K μ).close t K μ false).close t K μ true

theorem add (h : Can t K μ V) (k : Can t K μ U) :
    Can t K μ (fun ω => V ω + U ω) := (conic _ _ _).plus h k

theorem scale (h : Can t K μ V) (ha : 0 ≤ a) :
    Can t K μ (fun ω => a * V ω) := (conic _ _ _).scale h ha

theorem equal (h : Can t K μ V) (he : ∀ ω, Minimizes t K μ ω → V ω = U ω) :
    Can t K μ U := Closure.equal h he

theorem sum {ι : Type} {G : ι → State → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Can t K μ (G i)) : Can t K μ (fun ω => ∑ i ∈ s, G i ω) := by
  induction s using Finset.induction_on with
  | empty => simpa using constant t K μ 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem bounded (h : Can t K μ V) : Bounded t K μ V := h.1

end Can

end Iso

end XY.Square.Pulse
