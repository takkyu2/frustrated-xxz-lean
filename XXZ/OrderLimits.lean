module

public import XXZ.BoundedScore

/-!
# Ordered limits of the two spectral signs preserve the analytic comparison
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

theorem rising (h : ∀ n, Ray.Envelope (score t K μ (F n)))
    (hv : Bounded t K μ V) (hf : ∀ n, Bounded t K μ (F n))
    (hm : ∀ ω, Minimizes t K μ ω → Monotone (fun n => F n ω))
    (hl : ∀ ω, Minimizes t K μ ω → Tendsto (fun n => F n ω) atTop (𝓝 (V ω))) :
    Ray.Envelope (score t K μ V) := by
  have hu (x n) : score t K μ (F n) x ≤ score t K μ V x :=
    hv.mono (fun ω hω => ge_of_tendsto (hl ω hω)
      ((eventually_ge_atTop n).mono fun i hi => hm ω hω hi)) x
  apply envelope_below (l := atTop) h
  · intro x _
    have hs : Monotone (fun n => score t K μ (F n) x) :=
      fun i j hij => (hf j).mono (fun ω hω => hm ω hω hij) x
    have hb : BddAbove (Set.range fun n => score t K μ (F n) x) :=
      ⟨_,Set.forall_mem_range.mpr (hu x)⟩
    have ht := tendsto_atTop_ciSup hs hb
    have he := le_of_tendsto ht (Eventually.of_forall (hu x))
    convert ht using 2
    exact le_antisymm (ceiling fun ω hω => le_of_tendsto_of_tendsto
      ((hl ω hω).const_add (x*ordinate ω)) ht
      (Eventually.of_forall fun n => (hf n).test hω x)) he
  obtain ⟨C,hC⟩ := hv.max
  exact ⟨C,fun n x => (hu _ _).trans (hC x)⟩

theorem falling (h : ∀ n, Ray.Envelope (score t K μ (F n)))
    (hv : Bounded t K μ V)
    (hf : ∀ n, ContinuousOn (F n) {ω | Minimizes t K μ ω})
    (hm : ∀ ω, Minimizes t K μ ω → Antitone (fun n => F n ω))
    (hl : ∀ ω, Minimizes t K μ ω → Tendsto (fun n => F n ω) atTop (𝓝 (V ω))) :
    Ray.Envelope (score t K μ V) := by
  have hs (x) : Antitone (fun n => score t K μ (F n) x) :=
    fun i j hij => (Bounded.cont (hf i)).mono (fun ω hω => hm ω hω hij) x
  apply envelope_below (l := atTop) h
  · intro x _
    have hu (n) : score t K μ V x ≤ score t K μ (F n) x :=
      (Bounded.cont (hf n)).mono (fun ω hω => le_of_tendsto (hl ω hω)
        ((eventually_ge_atTop n).mono fun _ hi => hm ω hω hi)) x
    have hb : BddBelow (Set.range fun n => score t K μ (F n) x) :=
      ⟨_,Set.forall_mem_range.mpr hu⟩
    have ht := tendsto_atTop_ciInf (hs x) hb
    let a := ⨅ n, score t K μ (F n) x
    choose u hu' he _ using fun n => score_max (hf n) x
    obtain ⟨ω,hω,g,hg,hw⟩ := (min_compact t K μ).tendsto_subseq
      (x := u) (fun n => hu' n)
    have hx (n) : a ≤ x * ordinate ω + F n ω := by
      apply le_of_tendsto_of_tendsto (ht.comp hg.tendsto_atTop)
        (((ordinate_cont.continuousAt.tendsto.comp hw).const_mul x).add
          ((hf n ω hω).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hw,
            Eventually.of_forall fun i => hu' (g i)⟩)))
      filter_upwards [hg.tendsto_atTop.eventually (eventually_ge_atTop n)] with i hi
      exact (he _).trans_le (add_le_add le_rfl (hm _ (hu' (g i)) hi))
    have he' : a ≤ x * ordinate ω + V ω :=
      ge_of_tendsto ((hl _ hω).const_add (x*ordinate ω)) (Eventually.of_forall hx)
    have heq : score t K μ V x = a := (ge_of_tendsto ht (Eventually.of_forall hu)).antisymm
      (he'.trans (hv.test hω x))
    rw [heq]
    exact ht
  obtain ⟨C,hC⟩ := (Bounded.cont (hf 0)).max
  exact ⟨C,fun n x => (hs x (Nat.zero_le n)).trans (hC x)⟩

end Iso

end XY.Square.Pulse
