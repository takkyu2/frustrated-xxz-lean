module

public import XXZ.StrongFilter
public import XXZ.StationaryPart

/-!
# Intrinsic stationary weight and strong local approximants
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

variable {F : ℕ → Spot}

def residue (t K μ : ℝ) (A : Spot) (ω : State) := ⨅ n, rest t K μ A n ω

theorem residue_limit (hw : Minimizes t K μ ω) (ha : PatchOp A) :
    Tendsto (fun n => rest t K μ A n ω) atTop (𝓝 (residue t K μ A ω)) :=
  tendsto_atTop_ciInf (rest_mono hw ha) ⟨0,Set.forall_mem_range.mpr fun n => (rest_bounds hw ha n).1⟩

theorem residue_bounds (hw : Minimizes t K μ ω) (ha : PatchOp A) :
    0 ≤ residue t K μ A ω ∧ residue t K μ A ω ≤ size t K μ ω A :=
  ⟨ge_of_tendsto (residue_limit hw ha) (Eventually.of_forall fun n => (rest_bounds hw ha n).1),
    le_of_tendsto (residue_limit hw ha) (Eventually.of_forall fun n => (rest_bounds hw ha n).2)⟩

theorem residue_le (hw : Minimizes t K μ ω) (ha : PatchOp A) (n : ℕ) :
    residue t K μ A ω ≤ rest t K μ A n ω := by
  exact le_of_tendsto (residue_limit hw ha) (by
    filter_upwards [eventually_ge_atTop n] with j hj using rest_mono hw ha hj)

theorem Silent.residue_eq (hs : Silent t K μ ω A) (hw : Minimizes t K μ ω) (ha : Drive d A) :
    residue t K μ A ω = 0 := tendsto_nhds_unique (residue_limit hw ha.patch) (hs.limit hw ha)

structure Approaches (t K μ : ℝ) (ω : State) (A : Spot) (F : ℕ → Spot) : Prop where
  patch : ∀ n, PatchOp (F n)
  reads : Tendsto (fun n => dot t K μ ω A (F n)) atTop (𝓝 (residue t K μ A ω))
  zero : Tendsto (fun n => fare t K μ ω (F n)) atTop (𝓝 0)
  bound : ∀ c, 2*residue t K μ A ω < c → ∀ᶠ n in atTop, size t K μ ω (F n) < c
  near : ∀ ε : ℝ, 0 < ε → ∃ k, ∀ᶠ n in atTop, size t K μ ω (F n-F k) < ε

theorem approach (hw : Minimizes t K μ ω) (ha : Drive d A) :
    ∃ F, Approaches t K μ ω A F := by
  obtain ⟨p,he,hh,hb,hn⟩ := (ha.realizes hw).strong (full_positive hw ha.patch)
    (residue_limit hw ha.patch)
  refine ⟨fun n => actP t K μ (p n) A,fun n => ha.patch.act _ _ _ _,he,
    hh.congr fun n => full_shift hw ha.patch _,?_,?_⟩
  · intro c hc
    filter_upwards [hb c hc] with n hu
    exact (size_act _ _ _ _ _ _ hw ha.patch).trans_lt hu
  intro ε he
  obtain ⟨k,hk⟩ := hn ε he
  refine ⟨k,?_⟩
  filter_upwards [hk] with n hu
  have hs : actP t K μ (p n-p k) A = actP t K μ (p n) A - actP t K μ (p k) A := by
    rw [actP,map_sub]; rfl
  rw [← hs]
  exact (size_act _ _ _ _ _ _ hw ha.patch).trans_lt hu


end XY.Square.Pulse
