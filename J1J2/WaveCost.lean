module

public import J1J2.Incident
public import XXZ.TorGap

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {L : ℕ} {X E F : Type} [Fintype X] [Fintype E] [Fintype F]
  {t K g : ℝ} {ω : State} {f : X ↪ Cell} {G : Instrument.Graph X E} {D : Instrument.Graph X F} {v : Site L ↪ X}
  {d : Bool → Cell}

def clipped (u : Site L → ℝ) (x : Cell) :=
  if liftSite L (project L x) = x then u (project L x) else 0

omit [Fintype X] in
theorem spread_eq (hv : ∀ i, f (v i) = liftSite L i)
    (u : Site L → ℝ) (x : X) : spread v u x = clipped u (f x) := by
  by_cases h : x ∈ Set.range v
  · obtain ⟨i,rfl⟩ := h
    simp [clipped,hv,show project L (liftSite L i) = i by simp [project,liftSite]]
  have hh : liftSite L (project L (f x)) ≠ f x := by
    intro he
    exact h ⟨_,f.injective ((hv _).trans he)⟩
  simp [spread,h,clipped,hh]

def toneCos (p : Site L) (d : Cell) := (tone p (project L d)).re

theorem clipped_prod (p i : Site L) (d : Cell) :
    cosWave p i * clipped (cosWave p) (liftSite L i + d) +
    sinWave p i * clipped (sinWave p) (liftSite L i + d) =
    (1-seamCost L d i / 2)*toneCos p d := by
  simp only [clipped,project_add,show project L (liftSite L i) = i by simp [project,liftSite],
    seamCost]
  split
  · have he := wave_norm p i
    simp only [cosWave,sinWave,toneCos,tone_add,Complex.mul_re,Complex.mul_im] at he ⊢
    linear_combination (tone p (project L d)).re * he
  · ring

/-- Quadratic bond-energy form parameterized by direction-dependent constant and cosine coefficients. -/
def edgeForm (G : Instrument.Graph X E) (A B : Bool → ℝ) (u : X → ℝ) :=
  ∑ e, (A (G.axis e) * ((u (G.site e))^2+(u (G.tip e))^2) +
    2 * B (G.axis e) * (u (G.site e)*u (G.tip e)))

theorem edge_form (h : Located d G f) (hg : G.Interior v) (hv : ∀ i, f (v i) = liftSite L i)
    (A B : Bool → ℝ) (u : Site L → ℝ) :
    edgeForm G A B (spread v u) =
      ∑ i, ∑ a, (2*A a*(u i)^2 +
        2*B a*(u i * clipped u (liftSite L i + d a))) := by
  have h1 := outgoing hg u (fun x a r => A a * r^2 +
      2*B a*(r * clipped u (f x+d a))) (by simp)
  have h2 := incoming h hg u (fun _ a r => A a * r^2) (by simp)
  calc
    _ = (∑ e, (A (G.axis e) * (spread v u (G.site e))^2 +
        2*B (G.axis e)*(spread v u (G.site e) * clipped u (f (G.site e)+d (G.axis e))))) +
        ∑ e, A (G.axis e) * (spread v u (G.tip e))^2 := by
      rw [edgeForm,← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [← h e,← spread_eq hv]
      ring
    _ = _ := by
      rw [h1,h2,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [hv]
      ring

def edgeEnergy (d : Bool → Cell) (A B : Bool → ℝ) (p : Site L) :=
  ∑ a, (2*A a + 2*B a*((1-block L (seamCost L (d a))/2)*toneCos p (d a)))

theorem edge_waves (h : Located d G f) (hg : G.Interior v) (hv : ∀ i, f (v i) = liftSite L i)
    (A B : Bool → ℝ) (p : Site L) :
    edgeForm G A B (spread v (cosWave p)) + edgeForm G A B (spread v (sinWave p)) =
      volume L * edgeEnergy d A B p := by
  simp only [edge_form h hg hv,← sum_add_distrib]
  rw [sum_comm,edgeEnergy,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have he (i) :
      2*A a*cosWave p i^2 + 2*B a*(cosWave p i*clipped (cosWave p) (liftSite L i + d a)) +
      (2*A a*sinWave p i^2 + 2*B a*(sinWave p i*clipped (sinWave p) (liftSite L i + d a))) =
      (2*A a+2*B a*toneCos p (d a)) - (B a*toneCos p (d a))*seamCost L (d a) i := by
    linear_combination 2*A a*wave_norm p i + 2*B a*clipped_prod p i (d a)
  simp only [he,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,block_formula]
  rw [show (Fintype.card (Site L) : ℝ) = volume L by rfl]
  have hv := volume_pos L
  field_simp
  ring

end FrustratedXXZ
