module

public import XXZ.DiskTest
public import XXZ.Scores

/-!
# Coincidence of local-field readings on an exposed face
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

open Ray

namespace Port

variable {a b c D ε : ℝ} {S : Finset ℝ}

variable {G : BulkOp} {U : Signal} {J : ℝ → BulkOp}
  {t K μ v : ℝ} {V : State → ℝ}

theorem Supports.lock (hc : Supports G U J)
    (h : ∀ ε > 0, ∃ (ι : Type) (_ : Fintype ι) (N : ι → Note) (P : ℝ),
      0 < P ∧ Locked N P ∧ Contest G J c D a b ε N) : a = b := by
  apply equal (c := c) (D := D)
  intro ε he S
  obtain ⟨ι,hi,N,P,hp,hl,ha⟩ := h (ε/4) (by positivity)
  let δ := ε/(16*Real.exp P)
  have hd : 0 < δ := by unfold δ; positivity
  have ht : 8*δ*Real.exp P ≤ 2*(ε/4) := by unfold δ; field_simp; norm_num
  obtain ⟨T,hh,hy,hs⟩ := ha.slopes hc (by positivity) hd hl
  obtain ⟨_,hb⟩ := hc.regular
  have hr := hh.recipe hc.localG hc.self hb hc.target (hc.runs hh hy) 1
  simpa only [show 2*(2*(ε/4)) = ε by ring] using certify hr hs hp hd ht S

theorem Supports.unique (hc : Supports G U J)
    (h : ∀ ε > 0, ∃ (ι : Type) (_ : Fintype ι) (N : ι → Note), Contest G J c D a b ε N) :
    a = b := by
  apply hc.lock (c := c) (D := D)
  intro ε he
  obtain ⟨ι,hi,N,hh⟩ := h (ε/2) (by positivity)
  obtain ⟨η,hη,ht⟩ := distribute (half_pos he) ι
  obtain ⟨n,hn,hr⟩ := ((eventually_gt_atTop 0).and
    (retune_close hc.localG hc.self hh.ok hη)).exists
  obtain ⟨P,hp,hl⟩ := retune_lock N hn
  have H (w : Observer) (hw : Arises G w) :
      |tune G (retune N n) w - tune G N w| ≤ ε/2 :=
    ht _ _ (fun i => (hr i).2 w hw)
  refine ⟨ι,hi,_,P,hp,hl,fun i => (hr i).1,?_,?_,?_⟩
  · intro x hx w hw
    linarith only [hh.upper x hx w hw,(abs_le.mp (H w hw)).2]
  · intro w hw
    linarith only [hh.center w hw,(abs_le.mp (H w hw)).2]
  intro x r h'
  obtain ⟨w,hw,hx'⟩ := hh.lower x r h'
  exact ⟨w,hw,by linarith only [hx',(abs_le.mp (H w hw.arises)).1]⟩

def RealizesAt (t K μ : ℝ) (w : Observer) (ω : State) :=
  Rapid (base t K μ) w ∧ Tracks w ω ∧ Minimizes t K μ ω

theorem Supports.face {A H : BulkOp}
    (hc : Supports (base t K μ) U (fun x : ℝ => H + x • A))
    (ha : ∀ w, Arises (base t K μ) w → |w A| ≤ D)
    (hs : Plays t K μ V)
    (hu : ∀ ω, Minimizes t K μ ω → ∀ w, Tracks w ω → Arises (base t K μ) w →
      w H + V ω ≤ c)
    (hl : ∀ d ∈ ({a,b} : Set ℝ), ∃ w ω, RealizesAt t K μ w ω ∧
      w H + V ω = c ∧ w A = d) :
    a = b := by
  apply hc.unique (c := c) (D := c+D)
  intro ε he
  obtain ⟨ι,hi,N,hN,hv⟩ := hs (ε/2) (half_pos he)
  refine ⟨ι,hi,N,hN,?_,?_,?_⟩
  · intro x hx w hw
    obtain ⟨ω,ho,ht⟩ := hw.state
    have hh : x * w A ≤ D := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (ha w hw)
    rw [map_add,map_smul,smul_eq_mul]
    linarith only [hh,he,hu _ ho _ ht hw,(abs_le.mp (hv w hw ω ho ht)).2]
  · intro w hw
    obtain ⟨ω,ho,ht⟩ := hw.state
    rw [zero_smul,add_zero]
    linarith only [he,hu _ ho _ ht hw,(abs_le.mp (hv w hw ω ho ht)).2]
  intro x r hr
  obtain ⟨w,ω,⟨hw,ht,ho⟩,hh,he'⟩ := hl r hr
  refine ⟨w,hw,?_⟩
  rw [map_add,map_smul,smul_eq_mul,he']
  linarith only [he,hh,(abs_le.mp (hv w hw.arises ω ho ht)).1]

end Port

end XY.Square.Pulse
