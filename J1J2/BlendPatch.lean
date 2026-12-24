module

public import J1J2.BlendCard

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Blend

variable {I : Type} [Fintype I] {K g c d e f : ℝ} {ω : State}


def cells (v : I → Point) (i j k l : I) :=
  (v i).data.fill (v j) (v k) (v l)

theorem fourth_value {u : I → ℝ} (h : Weights u) (v : I → Point) :
    fourth u (fun i j k l => (cells v i j k l).read c d e f) =
    3000000^3 * avg u (fun i => (v i).data.value
      (avg u (Point.anis ∘ v)) (avg u (Point.ratio ∘ v)) (avg u (Point.ratio ∘ v)) c d e f) := by
  have hh (i : I) : third u (fun j k l => (cells v i j k l).read c d e f) =
    3000000^3*(v i).data.value (avg u (Point.anis ∘ v))
      (avg u (Point.ratio ∘ v)) (avg u (Point.ratio ∘ v)) c d e f := by
    rw [← Card.mix h]
    simp only [cells,Card.read_fill,Function.comp_apply,third,second,avg_mul]
  simp only [fourth,hh,avg_mul]

def Encloses (v : I → Point) (K g : ℝ) :=
  ∃ u, Weights u ∧ avg u (Point.anis ∘ v) = K ∧ avg u (Point.ratio ∘ v) = g

def deficit (p : Point) (K g : ℝ) (ω : State) :=
  p.data.value K g g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω)

def Excludes (β : ℝ) (p : Point) := ∀ {K g : ℝ} {ω : State},
  0 ≤ K → K ≤ 1 → 0 ≤ g → g ≤ 1/3 →
  Minimizer (1/2) K g ω → Balanced ω → XY.Symmetric ω → bx ω < β → deficit p K g ω < 0

theorem floor {β : ℝ} {v : I → Point} (hp : ∀ i, Excludes β (v i))
    (hv : Verified (cells v)) (ha : Encloses v K g)
    (hk : 0 ≤ K) (hk' : K ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1/3)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) (hs : XY.Symmetric ω) :
    β ≤ bx ω := by
  obtain ⟨u,hu,hk0,hg0⟩ := ha
  obtain ⟨hc,hd,he,hf⟩ := Diamond.limits hw.1 hb
  have hn := hv.nonneg hu hc hd he hf
  rw [fourth_value hu,hk0,hg0] at hn
  by_contra! ht
  have h0 : avg u (fun i => deficit (v i) K g ω) < 0 :=
    hu.neg (fun i => hp i hk hk' hg hg' hw hb hs ht)
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg (by norm_num) h0)


end Blend
end FrustratedXXZ
