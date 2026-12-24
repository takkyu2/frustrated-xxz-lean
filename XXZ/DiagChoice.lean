module

public import XXZ.RealizeBox

/-!
# A diagonal choice of good boxes for finitely many sequences of local excitations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}


def Series.along (a : Series t K μ η) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) : Series t K μ η :=
  ⟨a.p ∘ g,a.grows.comp hg,a.small.comp hg,a.tends.comp hg⟩

theorem tendsto_diag {f g : ℕ → ℝ}
    (hh : ∀ n, |f n - g n| ≤ 1/((n:ℝ)+1)) (h : Tendsto g atTop (𝓝 z)) :
    Tendsto f atTop (𝓝 z) := by
  have hz : Tendsto (fun n => f n - g n) atTop (𝓝 0) :=
    squeeze_zero_norm (by simpa only [Real.norm_eq_abs] using hh) tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [sub_add_cancel,zero_add] using hz.add h

theorem diag_choice {P : ℕ → ℕ → Prop} {f k : κ → ℕ → ℕ → ℝ} {h w : κ → ℕ → ℝ}
    (hp : ∀ n, ∀ᶠ i in atTop, P n i)
    (hf : ∀ j n, Tendsto (f j n) atTop (𝓝 (h j n)))
    (hk : ∀ j n, Tendsto (k j n) atTop (𝓝 (w j n))) :
    ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧ (∀ n, P n (g n)) ∧
      (∀ j n, |f j n (g n) - h j n| ≤ 1/((n:ℝ)+1)) ∧
      (∀ j n, |k j n (g n) - w j n| ≤ 1/((n:ℝ)+1)) := by
  have good (n : ℕ) : ∃ i, n ≤ i ∧ P n i ∧
      (∀ j, |f j n i - h j n| ≤ 1/((n:ℝ)+1)) ∧ (∀ j, |k j n i - w j n| ≤ 1/((n:ℝ)+1)) := by
    have he : 0 < 1/((n:ℝ)+1) := by positivity
    refine Eventually.exists ((eventually_ge_atTop n).and ((hp n).and
      ((eventually_all.mpr fun j => ?_).and (eventually_all.mpr fun j => ?_))))
    · filter_upwards [Metric.tendsto_nhds.mp (hf j n) _ he] with i hi
      exact le_of_lt (by rwa [Real.dist_eq] at hi)
    filter_upwards [Metric.tendsto_nhds.mp (hk j n) _ he] with i hi
    exact le_of_lt (by rwa [Real.dist_eq] at hi)
  choose g hg hp' h1 h2 using good
  exact ⟨g,tendsto_atTop_mono hg tendsto_id,hp',fun j n => h1 n j,fun j n => h2 n j⟩

variable {F : ℕ → Spot}

theorem Series.array (a : Series t K μ η) (hw : Minimizes t K μ η)
    (hf : Cheap t K μ η F) (ha : PatchOp A)
    (hc : ∀ n, Pulse.size t K μ η (F n) < C)
    (hd : Tendsto (fun n => dot t K μ η A (F n)) atTop (𝓝 z))
    (x : ∀ i, κ → Site (a.p i).L) :
    ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧
      (∀ n j, XY.mass (act (a.p (g n)) (F n) (x (g n) j)) ≤ C) ∧
      (∀ j, Tendsto (fun n => (ev (act (a.p (g n)) (F n) (x (g n) j))
        (a.p (g n)).H).re) atTop (𝓝 0)) ∧
      (∀ j, Tendsto (fun n => (br (act (a.p (g n)) A (x (g n) j))
        (act (a.p (g n)) (F n) (x (g n) j))).re) atTop (𝓝 z)) := by
  have hp (n) : ∀ᶠ i in atTop, ∀ j, XY.mass (act (a.p i) (F n) (x i j)) ≤ C :=
    eventually_all.mpr fun j => (a.mass hw (hf.patch n) (fun i => x i j)).eventually
      (ge_mem_nhds (hc n))
  obtain ⟨g,hg,hu,he,hb⟩ := diag_choice hp
    (fun j n => a.charge hw (hf.patch n) (fun i => x i j))
    (fun j n => a.overlap hw ha (hf.patch n) (fun i => x i j))
  exact ⟨g,hg,hu,fun j => tendsto_diag (he j) hf.vanishes,fun j => tendsto_diag (hb j) hd⟩


end XY.Square.Selection
