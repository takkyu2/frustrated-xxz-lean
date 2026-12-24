module

public import J1J2.Oscillators

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {L : ℕ} {X E F : Type} [Fintype X] [Fintype E] [Fintype F]
  {t K g : ℝ} {ω : State} {f : X ↪ Cell} {G : Instrument.Graph X E} {D : Instrument.Graph X F} {v : Site L ↪ X}
  {d : Bool → Cell}

def gradientEnergy (p : Site L) := edgeEnergy step (fun _ => 1) (fun _ => -1) p

theorem gradient_waves (h : G.Lattice f) (hg : G.Interior v)
    (hv : ∀ i, f (v i) = liftSite L i) (p : Site L) :
    dirichlet G (spread v (cosWave p)) + dirichlet G (spread v (sinWave p)) =
      volume L * gradientEnergy p := by
  have he (u) : dirichlet G u = edgeForm G (fun _ => 1) (fun _ => -1) u :=
    sum_congr rfl fun e _ => by ring
  rw [he,he]
  exact edge_waves (d:=step) h hg hv _ _ p

/-- The finite-window first-moment response inequality holds for every infinite-volume minimizer,
with boundary seam terms displayed explicitly in both energy layers. -/
theorem wave_response (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g ≤ 1/2)
    (hw : Minimizer (1/2) K g ω) (p : Site L) (r : ℝ) :
    16 * (1-2*g) * r * fejer (laplace (transverseKernel ω)) p ≤
      layerEnergy ω (1/2) K step p + g * layerEnergy ω (-(1/2)) K diagStep p +
      (1-2*g)*r^2 * gradientEnergy p := by
  obtain ⟨s,hs,w,_,hp,hi,_,_⟩ := cover (liftSite L) (liftSite L) false
  have : Nonempty s := hs.to_subtype
  have hv : ∀ i, inPatch s (w i) = liftSite L i := hi
  have he (u) := response_energy false hp (by norm_num : (0:ℝ) ≤ 1/2) hk hg hu hw u r
  have hi : ⇑(w.trans (inPatch s)) = ⇑(liftSite L) := funext hv
  have hb := add_le_add (he (cosWave p)) (he (sinWave p))
  simp only [hi,Instrument.weight,Instrument.kernel,
    show Instrument.spin false (inPatch s) = spinX by rfl,Bool.false_eq_true,ite_false] at hb
  have ha := osc_waves hw.1 hp hv p (1/2) K g
  have hd := gradient_waves hp.nearest hp.full hv p
  apply le_of_mul_le_mul_right _ (volume_pos L)
  rw [mul_assoc,fejer_form]
  change _*(shape _ _ (cosWave p) + shape _ _ (sinWave p)) ≤ _
  linear_combination hb + ha + (1-2*g)*r^2*hd

/-- Ideal bulk wave cost without boundary seam terms. -/
def band (ω : State) (t K : ℝ) (d : Bool → Cell) (p : Site L) :=
  ∑ a, (2*baseCost ω t K (d a) + 2*waveCost ω t K (d a)*toneCos p (d a))

def leak (B : Bool → ℝ) (d : Bool → Cell) (L : ℕ) :=
  ∑ a, |B a| * block L (seamCost L (d a))

theorem leak_nonneg (B d L) : 0 ≤ leak B d L :=
  sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (by
    rw [block_formula]
    exact div_nonneg (sum_nonneg fun i _ => seamCost_nonneg ..) (volume_pos _).le)

theorem leak_limit (B d) : Tendsto (leak B d) atTop (𝓝 0) := by
  unfold leak
  have h := tendsto_finsetSum (s:=univ) fun (a : Bool) _ =>
    (seamCost_limit (d a)).const_mul |B a|
  simpa only [mul_zero,sum_const_zero] using h

theorem toneCos_bound (p : Site L) (x : Cell) : |toneCos p x| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (by simp)

theorem edge_le (d : Bool → Cell) (A B : Bool → ℝ) (p : Site L) :
    edgeEnergy d A B p ≤
      (∑ a, (2*A a + 2*B a*toneCos p (d a))) + leak B d L := by
  rw [edgeEnergy,leak,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have hi : -(B a*toneCos p (d a)) ≤ |B a| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (toneCos_bound p (d a)) (abs_nonneg (B a))
  have he : 0 ≤ block L (seamCost L (d a)) := by
    rw [block_formula]
    exact div_nonneg (sum_nonneg fun i _ => seamCost_nonneg ..) (volume_pos _).le
  linarith only [mul_le_mul_of_nonneg_right hi he]

theorem gradient_le (p : Site L) :
    gradientEnergy p ≤ 4*(1-gamma p) + leak (fun _ => -1) step L := by
  refine (edge_le step (fun _ => 1) (fun _ => -1) p).trans_eq ?_
  simp only [Fintype.sum_bool,toneCos,gamma,cosP]
  ring

end FrustratedXXZ
