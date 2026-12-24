module

public import XXZ.BoardScore

/-!
# Uniform closure of the staggered spectral tests and static corrections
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

variable {F H : State → ℝ}


def Test (t K : ℝ) (V : State → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (F : State → ℝ) (b c : ℝ), OnFace t K F ∧ Listens t K (2*K) F ∧
    ∀ ω, Minimizes t K (2*K) ω →
      |F ω - densityEnergy 0 b (2*b) ω + c - V ω| ≤ ε

namespace Test

theorem const (t K c : ℝ) : Test t K (fun _ => c) := by
  intro ε he
  exact ⟨fun _ => 0,0,c,continuousOn_const,Listens.zero _ _ _,fun _ _ => by simpa [densityEnergy] using he.le⟩

theorem static (t K b : ℝ) : Test t K (fun ω => -densityEnergy 0 b (2*b) ω) := by
  intro ε he
  exact ⟨fun _ => 0,b,0,continuousOn_const,Listens.zero _ _ _,fun _ _ => by simpa using he.le⟩

theorem congr (h : Test t K F) (he : ∀ ω, Minimizes t K (2*K) ω → F ω = H ω) :
    Test t K H := by
  intro ε hε
  obtain ⟨U,b,c,hu,hs,hv⟩ := h ε hε
  exact ⟨U,b,c,hu,hs,fun ω hw => by rw [← he ω hw]; exact hv ω hw⟩

theorem add (h : Test t K F) (k : Test t K H) : Test t K (fun ω => F ω + H ω) := by
  intro ε he
  obtain ⟨U,a,c,hu,hs,hU⟩ := h _ (half_pos he)
  obtain ⟨V,b,d,hv,ht,hV⟩ := k _ (half_pos he)
  refine ⟨fun ω => U ω + V ω,a+b,c+d,ContinuousOn.add hu hv,hs.add ht,fun ω hw => ?_⟩
  have he' := abs_le.mp (hU ω hw)
  have hh := abs_le.mp (hV ω hw)
  simp only [densityEnergy] at *
  rw [abs_le]
  constructor <;> linarith only [he',hh]

theorem scale (h : Test t K F) (ha : 0 ≤ a) : Test t K (fun ω => a*F ω) := by
  intro ε he
  obtain ⟨U,b,c,hu,hs,hU⟩ := h (ε/(a+1)) (by positivity)
  refine ⟨fun ω => a * U ω,a*b,a*c,continuousOn_const.mul hu,hs.scale ha,fun ω hw => ?_⟩
  have he' := (le_div_iff₀' (by positivity : 0 < a+1)).mp (hU ω hw)
  apply le_trans _ he'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))
  rw [← abs_of_nonneg ha,← abs_mul]
  simp only [densityEnergy,abs_of_nonneg ha]
  exact le_of_eq (congrArg abs (by ring))

theorem sum {ι : Type} {V : ι → State → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Test t K (V i)) : Test t K (fun ω => ∑ i ∈ s, V i ω) := by
  induction s using Finset.induction_on with
  | empty => simpa using const t K 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem uniform (h : ∀ ε : ℝ, 0 < ε → ∃ F, Test t K F ∧
    ∀ ω, Minimizes t K (2*K) ω → |F ω - V ω| ≤ ε) : Test t K V := by
  intro ε he
  obtain ⟨F,hF,hh⟩ := h _ (half_pos he)
  obtain ⟨U,b,c,hu,hs,hU⟩ := hF _ (half_pos he)
  refine ⟨_,b,c,hu,hs,fun ω hw => ?_⟩
  exact (abs_sub_le _ (F ω) _).trans
    ((add_le_add (hU ω hw) (hh ω hw)).trans_eq (add_halves ε))

theorem cont (h : Test t K V) : OnFace t K V := by
  apply approx_cont
  intro ε he
  obtain ⟨U,b,c,hu,_,hU⟩ := h ε he
  exact ⟨fun ω => U ω - densityEnergy 0 b (2*b) ω + c,
    (ContinuousOn.sub hu (continuous_densityEnergy ..).continuousOn).add continuousOn_const,hU⟩

end Test

end Axis

end XY.Square.Pulse
