module

public import XXZ.Waveform

/-!
# Reduction of a periodic support test to static inequalities
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Waveform

variable {X : Type} [Fintype X] {w : Waveform X}
  {s P a b R ε δ : ℝ} {z : ℂ} {S : Finset ℝ} {f : ℝ → ℝ}

def Small (w : Waveform X) (P s δ : ℝ) (z : ℂ) :=
  (∀ r : ℂ, ‖r‖ ≤ P+1 → ‖(w.atTime z r).tail s‖ ≤ δ) ∧
  (∀ u ∈ Set.Icc 0 P, ‖(w.atTime z u).rest s‖ ≤ δ)

def Objective (w : Waveform X) (s : ℝ) (z : ℂ) := (w.atTime z 0).target s

theorem at_real (h : w.Smooth) (s t : ℝ) (z : ℂ) :
    (w.atTime z t).target s = w.Objective s z := by
  rw [Frame.target,h.fixed]; rfl

theorem cap (h : w.Smooth) (hs : w.Small P s δ z)
    (hu : Cap (w.Objective s z) (a+δ)) : Ceiling (w.normal s z) P a (2*δ) := by
  intro t ht ψ
  rw [rate,h.form,show a+2*δ = a+δ+δ by ring]
  have hh := hs.1 t (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]; linarith [ht.2])
  exact Frame.upper (h.valid z t) (by rw [at_real h]; exact hu) hh ψ

theorem earn (h : w.Smooth) (hp : 0 < P) (hs : w.Small P s δ z)
    (hl : Earn (w.Objective s z) (a-δ)) : Start (w.normal s z) a (2*δ) := by
  have hh := hs.1 0 (by rw [norm_zero]; linarith)
  obtain ⟨ψ,hψ,hb⟩ := Frame.lower (by simpa using h.valid z 0 :
    (w.atTime z 0).Valid) hl hh
  exact ⟨ψ,hψ,by rw [rate,h.form,Complex.ofReal_zero,show a-2*δ = a-δ-δ by ring]; exact hb⟩

theorem near (h : w.Smooth) (hd : 0 < δ) (hs : w.Small P s δ z)
    (hu : ∀ t ∈ Set.Icc 0 P, Cap (w.Objective s z + s^2 • (w.atTime z t).correction) (a+δ)) :
    Near (w.normal s z) P a (2*δ) := by
  intro t ht
  constructor
  · refine (rate_bound (h.tail s z) (h.main s z) t (fun r hr => hs.1 r ?_)).trans (by linarith)
    have hh : ‖r-(t:ℂ)‖ = 1 := by rw [← dist_eq_norm]; exact hr
    have he := norm_le_norm_sub_add r (t:ℂ)
    rw [hh,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1] at he
    linarith [ht.2]
  intro ψ
  rw [h.form,show a+2*δ = a+δ+δ by ring]
  exact Frame.tangent (h.valid z t) (by rw [at_real h]; exact hu t ht) (hs.2 t ht) ψ

def TestsAt (w : Waveform X) (P s : ℝ) (z : ℂ) (a δ : ℝ) :=
  Cap (w.Objective s z) (a+δ) ∧ Earn (w.Objective s z) (a-δ) ∧
    ∀ t ∈ Set.Icc 0 P, Cap (w.Objective s z + s^2 • (w.atTime z t).correction) (a+δ)

theorem stationary (hp : 0 < P) (h : w.Smooth)
    (he : Endpoints (w.rotate s) P) (hs : Schedule (fun z (t : ℝ) => w.drive s z t) P)
    (hf : Continuous f) (hb : 0 < b) (hd : 0 < δ) (ht : 8*δ*Real.exp P ≤ ε*b)
    {M : ℝ} (hr : R ≤ M) (hr' : ∀ x ∈ S, ‖x‖ ≤ M)
    (hc : ∀ z : ℂ, ‖z‖ ≤ M → w.Small P s δ z)
    (hm : ∀ z : ℂ, ‖z‖ ≤ M → w.TestsAt P s z (a+b*f z.re) δ) :
    Ray.Approx f R ε S := by
  refine reach hp (h.rot _) he (h.cont _) (h.flow _) hs hf hb (by positivity : 0 < 2*δ)
    (by linarith) (fun z hz => cap h (hc z (hz.trans hr)) (hm z (hz.trans hr)).1) ?_
  intro x hx _
  have hu : ‖(x:ℂ)‖ ≤ M := by simpa using hr' x hx
  exact ⟨near h hd (hc _ hu) (hm _ hu).2.2,earn h hp (hc _ hu) (hm _ hu).2.1⟩

end Waveform

end XY.Square.Pulse
