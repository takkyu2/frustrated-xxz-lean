module

public import XXZ.TileData

/-!
# Limiting mixtures with the prescribed diagonal data, energy and transverse moment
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

variable {a : Series t K μ η} {F : ℕ → Spot}
variable {ι : Type} [Fintype ι] {u : κ → Waves a} {r : ℝ}

open Coins
variable {D : ℝ}
variable {s : Scale κ C}

variable {L : ℕ} {g : Site L → Waves a} {l : Scale (Site L) C}
variable {h E : ℝ} {x : Cell} {b : Bool}

structure Record (t K μ : ℝ) (η : State) (b : Bool) (D : ℝ)
    (L : ℕ) (m : Table (Site L)) : Prop where
  mem : m ∈ ensembles (Site L)
  pays : m ∈ closure (Pays L b D)
  energy : total t K μ L m = total t K μ L (XY.pull (liftSite L) η)
  spin : transverse (image m) = transverse η
  cylinders : ∀ w : Word Cell, (image m (cyl w)).re = (approx η L (cyl w)).re

theorem Regular.record (hs : Regular a g l) (hg : Bundle a g C)
    (he : ∀ᶠ p in iter, Selection.tiled l g L p ∈ Pays L b D) :
    ∃ m, Record t K μ η b D L m := by
  obtain ⟨v,hv⟩ := Ultrafilter.exists_le iter
  let m := Selection.tiled l g L
  have hh : ∀ᶠ p in (v : Filter _), m p ∈ ensembles (Site L) := by
    filter_upwards [he.filter_mono hv] with p hp
    obtain ⟨P,hP,_⟩ := hp
    change m p = _ at hP
    rw [hP]
    exact P.closed
  obtain ⟨n,hn,hv'⟩ := (compact _).ultrafilter_le_nhds' (v.map m) hh
  have ht : Tendsto m v (𝓝 n) := hv'
  have hte : Continuous (total t K μ L) := by
    unfold total XY.total XY.pair countPairs joint
    fun_prop
  refine ⟨n,hn,isClosed_closure.mem_of_tendsto ht
    ((he.filter_mono hv).mono fun _ h => subset_closure h),?_,?_,?_⟩
  · exact tendsto_nhds_unique ((hte.tendsto n).comp ht) ((hs.tiled hg L).mono_left hv)
  · exact tendsto_nhds_unique ((continuous_transverse.comp (image_cont L) |>.tendsto n).comp ht)
      ((hs.spin hg L).mono_left hv)
  intro w
  exact tendsto_nhds_unique
    (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_pi_nhds.mp (((image_cont L).tendsto n).comp ht) (cyl w)))
    ((hg.cylinder_image l L w).mono_left hv)

theorem payment_size (L : ℕ) {d : ℝ} (hd : 0 < d) :
    d/1536 * volume L + volume L * ((1/192)^2*(8*(3*d))) <
      (volume L-(L+3:ℝ)) * (1/192 * d) := by
  rw [volume_eq]
  have hn : (0:ℝ) ≤ L := by positivity
  linarith only [mul_nonneg hn hd.le,mul_nonneg (sq_nonneg (L:ℝ)) hd.le,hd]

theorem AlignedState.records (hw : AlignedState t K μ η) (ht : 0 < t)
    (hp : 0 < (amplitude η).re)
    (hb : 0 < residue t K μ (Pulse.jump x (x+step b)) η) :
    ∃ D : ℝ, 0 < D ∧ ∀ L, ∃ m, Record t K μ η b D L m := by
  let d := residue t K μ (Pulse.jump x (x+step b)) η
  change 0 < d at hb
  refine ⟨d/1536,by positivity,fun L => ?_⟩
  obtain ⟨a⟩ := hw.series
  have hv := jump_drive x (x+step b)
  obtain ⟨F,hF⟩ := approach hw.minimum hv
  obtain ⟨a',u,hu⟩ := shadow_fit a hw.minimum hv.patch hF
    (show 2*d < 3*d by linarith) (basePt L x)
  obtain ⟨l⟩ := scale_exists (Site L) (show 0 < 3*d by positivity)
  have hg := shadows hu
  have hs := hg.regular l ht hw.condensed rfl hp
  exact hs.record hg (hg.pays l _ hu (payment_size L hb))

end XY.Square.Selection
