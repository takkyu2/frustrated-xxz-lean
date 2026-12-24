module

public import XXZ.NoteOp

/-!
# Periodic comparison for finitely many distinct frequencies
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] {G : BulkOp} {N : ι → Note}
  {P M ε δ : ℝ} {B : Signal} {J : ℝ → BulkOp} {f : ℝ → ℝ}

def tune (G : BulkOp) (N : ι → Note) (w : Observer) := ∑ i, (N i).term G w

structure Fits (G : BulkOp) (J : ℝ → BulkOp) (f : ℝ → ℝ) (M ε : ℝ) (N : ι → Note) : Prop where
  ok : ∀ i, (N i).Works
  upper : ∀ x : ℝ, ‖x‖ ≤ M → ∀ w, Arises G w → w (J x) + tune G N w < f x + ε
  lower : ∀ x : ℝ, ‖x‖ ≤ M → ∃ w, Rapid G w ∧ f x - ε < w (J x) + tune G N w

def Locked (N : ι → Note) (P : ℝ) :=
  (∀ i, EvenTone P (N i).v) ∧ Function.Injective (fun i => (N i).v)

theorem distribute {ε : ℝ} (he : 0 < ε) (ι : Type) [Fintype ι] :
    ∃ η : ℝ, 0 < η ∧ ∀ f g : ι → ℝ, (∀ i, |f i - g i| ≤ η) →
      |∑ i, f i - ∑ i, g i| ≤ ε := by
  refine ⟨ε/(Fintype.card ι + 1),by positivity,?_⟩
  intro f g h
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  field_simp
  linarith

theorem Fits.static (h : Fits G J f M ε N)
    (hc : Carrier G B J) (he : 0 < ε) (hd : 0 < δ) (hl : Locked N P) :
    ∃ T : ι → Tone, Chord G T P ∧ (∀ i, Allowed (T i).X ∧ Allowed (T i).Y) ∧
      Static G (fun x => J x + effect T) (fun t => fine G (leftOver T t)) f M P (2*ε) δ := by
  obtain ⟨η,hη,hs⟩ := distribute he ι
  let b := min η (δ/2/4^(Fintype.card ι))
  have hb : 0 < b := by unfold b; positivity
  choose T ht hv hy hk using fun i => (h.ok i).make hc.localG hc.self hb
  have hh : Chord G T P := by
    refine ⟨ht,fun i => ?_,fun i j hij => hl.2 ?_⟩
    · rw [hv]; exact hl.1 _
    exact (hv i).symm.trans (hij.trans (hv j))
  have hm (w : Observer) (hw : Arises G w) :
      |w (effect T) - tune G N w| ≤ ε := by
    rw [effect,map_sum]
    exact hs _ (fun i => (N i).term G w) fun i =>
      (hk i w (hw.passive hc.localG hc.self)).2.trans (min_le_left _ _)
  refine ⟨T,hh,hy,hc.varies.add (Varies.const hh.local_effect),hh.variation hc.localG,?_,?_,?_⟩
  · intro x hx w hw
    rw [map_add]
    linarith only [(abs_le.mp (hm _ hw)).2,h.upper _ hx _ hw]
  · intro x hx
    obtain ⟨w,hw,hx'⟩ := h.lower _ hx
    exact ⟨w,hw,by rw [map_add]; linarith only [(abs_le.mp (hm _ hw.arises)).1,hx']⟩
  intro t _ w hw
  have hu := hw.passive hc.localG hc.self
  apply (hh.guard hu hb.le (fun i => (hk i w hu).1) t).trans_lt
  have h₀ : b ≤ δ/2/4^(Fintype.card ι) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h₀
  linarith

theorem locked_test (hc : Carrier G B J) (hf : Continuous f)
    (h : ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ (ι : Type) (_ : Fintype ι) (N : ι → Note) (P : ℝ),
        0 < P ∧ Locked N P ∧ Fits G J f M ε N) :
    Ray.Envelope f := by
  apply periodic hf
  intro M hM ε he
  obtain ⟨ι,hi,N,P,hp,hl,ha⟩ := h M (ε/2) hM (by positivity)
  refine ⟨P,hp,?_⟩
  intro δ hd
  obtain ⟨T,ht,hy,hs⟩ := ha.static hc (by positivity) hd hl
  rw [show 2*(ε/2) = ε by ring] at hs
  obtain ⟨_,hb⟩ := hc.regular
  exact (ht.recipe hc.localG hc.self hb hc.target (hc.runs ht hy) M).access hs hf hd

end XY.Square.Pulse
