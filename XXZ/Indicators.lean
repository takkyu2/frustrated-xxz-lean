module

public import XXZ.Beam

/-!
# Disjoint indicator masks reproduce two local spectral moments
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

open Selection Port

open Spectral
variable {z : ℂ} {D E : Spot}

open Polynomial
variable {ι : Type} [Fintype ι] {w : Observer} {G : BulkOp} {p q : Spectral.P}
  {r R ε : ℝ} {g : (L : ℕ) → Site L → ι}

def channel (g : (L : ℕ) → Site L → ι) (k : ι) : Mask :=
  fun L i => if g L i = k then 1 else 0

omit [Fintype ι] in
theorem channel_small (g : (L : ℕ) → Site L → ι) (k : ι) : SmallMask (channel g k) := by
  intro L i
  unfold channel
  split <;> simp

theorem diagonal (h : Unmixed g A B) :
    (∑ k, bracket (spread (channel g k) A) (spread (channel g k) B)) =
      orbit (coupled A B) := by
  funext L
  simp only [Finset.sum_apply,spread_pair,orbit_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (g L i)]
  · rw [sum_eq_single i]
    · simp only [channel,ite_true,mul_one,one_smul]
      rfl
    · intro j _ hj
      by_cases he : g L i = g L j
      · simp [adOp,(h L i j he hj.symm).eq]
      simp [channel,Ne.symm he]
    simp
  · intro k _ hk
    simp [channel,Ne.symm hk]
  simp

def SplitsAt (G : BulkOp) (A : Spot) (p : Spectral.P) (g : (L : ℕ) → Site L → ι) :=
  ∀ w : Observer, (∑ k, lines G w (spread (channel g k) A) p) = patchLines G w A p

theorem splits_of (h : Unmixed g (localD G (onPatch G p A)) (star A)) :
    SplitsAt G A p g := by
  intro w
  simp only [lines_eq,spread_poly,d_spread,spread_adj,← sum_div,← map_sum,diagonal h]
  rfl

theorem split_two (ha : PatchOp A) (t K μ : ℝ) (p q : Spectral.P) :
    ∃ (ι : Type) (_ : Fintype ι) (g : (L : ℕ) → Site L → ι),
      SplitsAt (base t K μ) A p g ∧ SplitsAt (base t K μ) A q g := by
  obtain ⟨s,hs⟩ := ((ha.poly t K μ p).der t K μ).separate ha.adj
  obtain ⟨u,hu⟩ := ((ha.poly t K μ q).der t K μ).separate ha.adj
  choose f hf using coloring s
  choose k hk using coloring u
  refine ⟨Tint s × Tint u,inferInstance,fun L i => (f L i,k L i),splits_of ?_,splits_of ?_⟩
  · exact fun L i j he hn => hs L i j (hf L i j (congrArg Prod.fst he) hn)
  exact fun L i j he hn => hu L i j (hk L i j (congrArg Prod.snd he) hn)

end Iso

end XY.Square.Pulse
