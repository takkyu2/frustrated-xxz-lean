module

public import J1J2.HarmonicGram

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Harmonic

open Sharp Moment

variable {L : ℕ} {x y u v : ℝ} {d : Cell}

variable {I R : Type} [Fintype I] [Fintype R]

variable {f : Cell → ℝ} {C X Y Z P B H K g : ℝ} {ω : State}

def displacement (loc : I → Cell) (k : R × I × I) := loc k.2.2-loc k.2.1
def amplitude (a b : R → I → ℝ) (k : R × I × I) := a k.1 k.2.1 * b k.1 k.2.2

def shell (loc : I → Cell) (a b : R → I → ℝ) (f : Cell → ℝ) :=
  ∑ k : R × I × I, amplitude a b k * mean f (displacement loc k)

def mass (a b : R → I → ℝ) := ∑ k, amplitude a b k

theorem panel_eq (loc : I → Cell) (a b : R → I → ℝ) :
    panel loc a b = packet (displacement loc) (amplitude a b) := by
  funext x y
  simp only [panel,packet,Fintype.sum_prod_type,displacement,amplitude]

theorem mass_eq (a b : R → I → ℝ) :
    mass a b = ∑ r, (∑ i, a r i) * (∑ i, b r i) := by
  simp only [mass,Fintype.sum_prod_type,amplitude,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_comm

theorem panel_limit (loc : I → Cell) (a b : R → I → ℝ)
    (he : ∀ x, f (-x) = f x) (hb : ∀ i, |f i| ≤ C) :
    Tendsto (read (panel loc a b) f) atTop (𝓝 (shell loc a b f)) := by
  rw [panel_eq]
  exact packet_limit _ _ he hb

theorem panel_contact (loc : I → Cell) (a b : R → I → ℝ) (hw : 0 ≤ mass a b) :
    ∃ A, Contact (panel loc a b) (mass a b) A := by
  rw [panel_eq]
  exact packet_contact _ _ hw

/-- Three families of filter taps yield the infrared panel cost: the first two fix the contact and observable,
while the third is chosen independently to tighten the bound. -/
theorem panel_fee (loc : I → Cell) (a b s : R → I → ℝ)
    (h : Ledger (panel loc a a) (panel loc b b) (panel loc b s) (panel loc s s)
      X Y Z P B H)
    (hw : 0 ≤ mass a b)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (hω : Minimizer (1/2) K g ω) (hb : Balanced ω) :
    4*(shell loc a b (transverseKernel ω)-mass a b * bx ω) ≤
      paid K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) X Y Z P B H := by
  obtain ⟨_,hc⟩ := panel_contact loc a b hw
  exact h.bound (paired loc a b) (paired loc b s) hc hk hg hu hω hb
    (panel_limit loc a b (kernel_even (kernel_pos false hω.1)) (kernel_le false hω.1))

end TorusFee.Harmonic
end FrustratedXXZ
