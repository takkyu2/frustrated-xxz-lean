module

public import XXZ.BoardPlays

/-!
# Joint analytic comparison of the staggered source and negative spectral tests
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


variable {ι : Type} [Fintype ι] {G : BulkOp} {N : ι → Note} {P : ℝ}

theorem perform (hg : LocalSum G) (hs : star G = G) (hl : Locked N P)
    (h : ∀ i, Admits (N i)) (he : 0 < ε) (hd : 0 < δ) :
    ∃ T : ι → Tone, Chord G T P ∧ (∀ i, Permitted (T i).X ∧ Permitted (T i).Y) ∧
      (∀ w, Arises G w → |w (effect T) - tune G N w| ≤ ε) ∧
      ∀ u : ℝ, ∀ w, Arises G w → w (fine G (leftOver T u)) < δ := by
  obtain ⟨η,hη,hh⟩ := distribute he ι
  let b := min η (δ/2/4^(Fintype.card ι))
  have hb : 0 < b := by unfold b; positivity
  choose T ht hv hy hk using fun i => (h i).sine.make hg hs hb
  have hc : Chord G T P := by
    refine ⟨ht,fun i => ?_,fun i j hij => hl.2 ?_⟩
    · rw [hv]; exact hl.1 _
    exact (hv i).symm.trans (hij.trans (hv j))
  refine ⟨T,hc,fun i => ?_,?_,?_⟩
  · rw [(hy i).1,(hy i).2]
    exact ⟨Permitted.zero,(h i).allowed⟩
  · intro w hw
    rw [effect,map_sum]
    exact hh _ (fun i => (N i).term G w) fun i =>
      (hk i w (hw.passive hg hs)).2.trans (min_le_left _ _)
  intro u w hw
  have hu := hw.passive hg hs
  apply (hc.guard hu hb.le (fun i => (hk i w hu).1) u).trans_lt
  have h₀ : b ≤ δ/2/4^(Fintype.card ι) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h₀
  linarith

theorem Listens.test {f : ℝ → ℝ} (h : Listens t K (2*K) V)
    (ht : 0 ≤ t) (hk : 2*t < K) (b : ℝ) (hf : Continuous f)
    (hu : ∀ x : ℝ, ∀ w, Arises (base t K (2*K)) w →
      ∃ ω, Minimizes t K (2*K) ω ∧ Tracks w ω ∧ w (signal b x) + V ω ≤ f x)
    (hl : ∀ x : ℝ, ∃ w, Rapid (base t K (2*K)) w ∧
      ∃ ω, Minimizes t K (2*K) ω ∧ Tracks w ω ∧ f x ≤ w (signal b x) + V ω) :
    Ray.Envelope f := by
  apply periodic hf
  intro M hM ε he
  have hq : 0 < ε/4 := by positivity
  have hg := base_local t K (2*K)
  have hs := base_self t K (2*K)
  obtain ⟨ι,hi,N,hN,hv⟩ := h _ hq
  obtain ⟨η,hη,hh⟩ := distribute hq ι
  obtain ⟨n,hn,hr⟩ := ((eventually_gt_atTop 0).and
    (Iso.sine_retune hg hs (fun i => (hN i).sine) hη)).exists
  obtain ⟨P,hp,hp'⟩ := retune_lock N hn
  refine ⟨P,hp,fun δ hd => ?_⟩
  obtain ⟨T,hc,hy,hx,hz⟩ := perform hg hs hp'
    (fun i => ⟨(hr i).1,(hN i).allowed⟩) hq hd
  obtain ⟨_,hb⟩ := beacon_mode b
  refine (hc.recipe hg hs hb (beacon_sym b) (runs ht hk b hc hy) M).access ?_ hf hd
  have hu' (w : Observer) (hw : Arises (base t K (2*K)) w) :
      |tune (base t K (2*K)) (retune N n) w - tune (base t K (2*K)) N w| ≤ ε/4 :=
    hh _ _ (fun i => (hr i).2 w hw)
  refine ⟨(signal_varies b).add (Varies.const hc.local_effect),hc.variation hg,?_,?_,
    fun u _ => hz u⟩
  · intro x _ w hw
    obtain ⟨ω,ho,ht,hm⟩ := hu x w hw
    rw [map_add]
    linarith only [he,hm,(abs_le.mp (hv w hw ω ho ht)).2,(abs_le.mp (hu' w hw)).2,
      (abs_le.mp (hx w hw)).2]
  intro x _
  obtain ⟨w,hw,ω,ho,ht,hm⟩ := hl x
  have ha := hw.arises
  refine ⟨w,hw,?_⟩
  rw [map_add]
  linarith only [he,hm,(abs_le.mp (hv w ha ω ho ht)).1,(abs_le.mp (hu' w ha)).1,
    (abs_le.mp (hx w ha)).1]

end Axis

end XY.Square.Pulse
