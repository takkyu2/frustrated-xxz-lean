module

public import XXZ.SineNote

/-!
# Uniform response of a disjoint family of current drives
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

open Disk Ray
variable {H Z : BulkOp} {Ω : Set ℂ} {e : Bool} {f : Mask}
  {ι : Type} [Fintype ι] {T : ι → Tone} {P δ ε : ℝ}

variable {n : Note} {N : ι → Note} {G : BulkOp} {g : (L : ℕ) → Site L → ι}

def entry (t μ : ℝ) (A : Spot) (v : ℝ) (ω : State) :=
  contact t μ ω - reply t (2*t) μ A v ω / 2

theorem entry_cont (ha : PatchOp A) (t μ : ℝ) (hv : 0 < v) :
    ContinuousOn (entry t μ A v) {ω | Minimizes t (2*t) μ ω} :=
  (contact_cont t μ).sub ((reply_cont ha _ _ _ hv).div_const _)

structure Concert (t μ : ℝ) (A : Spot) (V : State → ℝ) (P ε δ : ℝ)
    (T : ι → Tone) : Prop where
  chord : Chord (base t (2*t) μ) T P
  amplitude : Masked A T
  readout : ∀ w, Arises (base t (2*t) μ) w → ∀ ω, Minimizes t (2*t) μ ω → Tracks w ω →
    |w (costOp t) + w (effect T) - V ω| < ε
  drift : ∀ u : ℝ, ∀ w, Arises (base t (2*t) μ) w →
    w (fine (base t (2*t) μ) (leftOver T u)) < δ

theorem concert (ha : Probe false A) (t μ : ℝ) (hv : 0 < v) (he : 0 < ε) :
    ∃ P > 0, ∀ δ > 0, ∃ (ι : Type) (_ : Fintype ι) (T : ι → Tone),
      Concert t μ A (entry t μ A v) P ε δ T := by
  let G := base t (2*t) μ
  have hg := base_local t (2*t) μ
  have hs := base_self t (2*t) μ
  have hq : 0 < ε/4 := by positivity
  obtain ⟨ι,hi,g,hg'⟩ := channels ha.patch t (2*t) μ (pow_pos hv 2) hq
  let N (i : ι) := Drive.note false A (channel g i) v
  have hn (i : ι) : SineNote (N i) := by
    refine ⟨hv,ha.patch.withMask (channel_small g i),rfl,?_⟩
    change star (spread _ A) = -spread _ A
    rw [spread_adj,ha.adj]
    simp
  obtain ⟨η,hη,ht⟩ := distribute hq ι
  obtain ⟨n,hp,hr⟩ := ((eventually_gt_atTop 0).and (sine_retune hg hs hn hη)).exists
  obtain ⟨P,hP,hl⟩ := retune_lock N hp
  refine ⟨P,hP,fun δ hd => ?_⟩
  obtain ⟨T,hh,hm,hx,hy⟩ := sine_chord hg hs hl (fun i => (hr i).1)
    (g := g) (A := A) (fun _ => rfl) hq hd
  refine ⟨ι,hi,T,hh,hm,?_,hy⟩
  intro w hw ω ho ho'
  have hu : |tune G (retune N n) w - tune G N w| ≤ ε/4 :=
    ht _ _ (fun i => (hr i).2 w hw)
  have hk := hg' w (hw.passive hg hs)
  have hz : tune G N w = -(∑ i, response (lines G w (spread (channel g i) A)) (v^2))/2 := by
    simp only [tune,N,Drive.note,Note.term,symSign,Bool.false_eq_true,ite_false,
      ← sum_div,sum_neg_distrib]
  rw [entry,read_cost ho ho',reply,← lines_agree ha.patch ho ho']
  unfold G at *
  rw [abs_lt]
  constructor <;> linarith only [hz,he,abs_le.mp hu,abs_le.mp (hx w hw),abs_le.mp hk]

end Iso

end XY.Square.Pulse
