module

public import XXZ.SelectZero
public import XXZ.Silent

/-!
# Separating the stationary weight by a sequence of local trial vectors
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

variable {d : Bool}

variable {C : Spot}

def rest (t K μ : ℝ) (A : Spot) (n : ℕ) (ω : State) :=
  integral t K μ ω A (low n)

theorem rest_bounds (h : Minimizes t K μ ω) (ha : PatchOp A) (n : ℕ) :
    0 ≤ rest t K μ A n ω ∧ rest t K μ A n ω ≤ size t K μ ω A := by
  rw [size_full]
  exact (integral_spec ha h).low_bounds _

theorem rest_mono (h : Minimizes t K μ ω) (ha : PatchOp A) :
    Antitone (fun n => rest t K μ A n ω) := (integral_spec ha h).decreases

theorem Silent.limit (h : Minimizes t K μ ω) (ha : Drive d A) (hs : Silent t K μ ω A) :
    Tendsto (fun n => rest t K μ A n ω) atTop (𝓝 0) := by
  obtain ⟨p,hp,he,hh⟩ := (ha.realizes h).select (full_positive h ha.patch)
  let F (n : ℕ) := actP t K μ (p n) A
  have hn : Cheap t K μ ω F := by
    refine ⟨fun n => ha.patch.act _ _ _ _,⟨2*(full t K μ ω A 1 + 1),?_,fun n => ?_⟩,?_⟩
    · have := (integral_spec ha.patch h).nn; positivity
    · exact (size_act _ _ _ _ _ _ h ha.patch).le.trans (hp n)
    exact he.congr (fun n => full_shift h ha.patch _)
  have hf : Tendsto (fun n => full t K μ ω A (p n)) atTop (𝓝 0) := hs _ hn
  simpa only [sub_add_cancel,add_zero] using! hh.add hf

theorem sign_score (ha : Drive d A) (t K μ : ℝ) (n : ℕ) :
    Score t K μ (fun ω =>
      (if d then 1 else (-1:ℝ)) * (size t K μ ω A - rest t K μ A n ω)) := by
  apply (ha.bank t K μ (high_bank n)).equal
  intro ω h
  rw [energyScore,rest,low,map_sub,(integral_spec ha.patch h).one,size_full,sub_sub_cancel]

theorem rest_cont (ha : Drive d A) (t K μ : ℝ) (n : ℕ) :
    ContinuousOn (rest t K μ A n) {ω | Minimizes t K μ ω} := by
  have he := (sign_score ha t K μ n).cont
  have h : ContinuousOn (fun ω => size t K μ ω A) {ω | Minimizes t K μ ω} :=
    measure_cont (ha.patch.adj.times ha.patch) t K μ
  cases d
  · apply (h.add he).congr
    intro x _
    simp
  apply (h.sub he).congr
  intro x _
  simp

end XY.Square.Pulse
