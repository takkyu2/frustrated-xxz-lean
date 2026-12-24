module

public import J1J2.SignedTest
public import J1J2.WaveBudget

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace Sharp

variable {L : ℕ} {X U E F : Type} [Fintype X] [Fintype U] [Fintype E] [Fintype F]
  {t K g : ℝ} {ω : State} {ψ : Wave (Site L)} {f : X ↪ Cell} {G : Instrument.Graph X E}
  {D : Instrument.Graph X F} {v : U ↪ X} {d : Bool → Cell}

open XY.Square.Momentum

def derivLayer (d : Bool → Cell) (f : Cell → ℝ) (x : Cell) := f x -
    (f (x+d false) + f (x-d false) + (f (x+d true) + f (x-d true)))/4

theorem integration_by_parts (h : Located d G f) (hv : G.Interior v)
    (u : U → ℝ) (b : Cell → ℝ) :
    ∑ e, (spread v u (G.site e) - spread v u (G.tip e)) *
      (b (f (G.site e)) - b (f (G.tip e))) =
    4 * ∑ i, u i * derivLayer d b (f (v i)) := by
  have h1 := outgoing hv u (fun i a r => r * (b (f i) - b (f i + d a))) (by simp)
  have h2 := incoming (d:=d) h hv u (fun i a r => r * (b (f i - d a) - b (f i))) (by simp)
  unfold Located at h
  rw [show (∑ e, (spread v u (G.site e) - spread v u (G.tip e)) *
      (b (f (G.site e)) - b (f (G.tip e)))) =
    (∑ e, spread v u (G.site e) * (b (f (G.site e)) - b (f (G.site e)+d (G.axis e)))) -
    (∑ e, spread v u (G.tip e) * (b (f (G.tip e)-d (G.axis e)) - b (f (G.tip e)))) by
      simp only [h,add_sub_cancel_right,sub_mul,sum_sub_distrib]]
  rw [h1,h2,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by simp only [Fintype.sum_bool,derivLayer]; ring


theorem gradient_response (q : Bool) (hv : G.Interior v) (h : Located d G f)
    (hw : TI ω) (u : U → ℝ) (r t K : ℝ) :
    readout ω f (mode (spin q f) (spread v u) *
      response q G f t K (scaledGradient G (spread v u) r)) =
    weight q t K * r * 4 * shape (derivLayer d (kernel q ω)) (v.trans f) u := by
  rw [mode_spread]
  simp only [readout,response,sum_mul,mul_sum,moment_sum,Complex.re_sum,shape]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hh (b c : X) : (moment (pull f ω) (spin q f b * spin q f c)).re =
      kernel q ω (f c - f b) := spin_kernel q hw f b c
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,moment_smul,moment_sub,
    Complex.re_ofReal_mul,Complex.sub_re,hh,Function.Embedding.trans_apply,scaledGradient]
  have ht (x) : derivLayer d (fun y => kernel q ω (y - f (v i))) x =
      derivLayer d (kernel q ω) (x-f (v i)) := by
    simp only [derivLayer,sub_right_comm,add_sub_right_comm]
  have hi := integration_by_parts h hv u (fun y => kernel q ω (y - f (v i)))
  simp only [ht] at hi
  calc
    _ = u i*(weight q t K*r) * ∑ e, (spread v u (G.site e) - spread v u (G.tip e)) *
        (kernel q ω (f (G.site e)-f (v i)) - kernel q ω (f (G.tip e)-f (v i))) := by
      rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
    _ = _ := by
      rw [hi]
      simp only [mul_sum]
      exact sum_congr rfl fun j _ => by ring


theorem response_energy [Nonempty X] (h : Patch G D f v)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) (hw : Minimizer (1/2) K g ω)
    (w : U → ℝ) (r : ℝ) :
    let u := spread v w
    let b := transverseKernel ω
    16 * r * (shape (laplace b) (v.trans f) w -
      g*shape (derivLayer diagStep b) (v.trans f) w) ≤
      readout ω f (osc (mode spinX u) (patchH G D (1/2) K g)) +
        r^2 * (dirichlet G u - g*dirichlet D u) := by
  have he := energy h hk hg hu hw w r
  dsimp only [drive,channel,price] at he
  rw [Matrix.mul_sub,Matrix.mul_smul] at he
  have hs (A B : Op X) :
      readout ω f (A - (g:ℂ) • B) = readout ω f A - g * readout ω f B := by
    rw [readout,moment_sub,moment_smul,Complex.sub_re,Complex.re_ofReal_mul]; rfl
  rw [hs,gradient_response (d:=step) false h.full h.nearest hw.1,
    gradient_response false h.corners h.diagonal hw.1] at he
  simp only [Instrument.weight,Instrument.kernel,
    show spin false f = spinX by rfl,Bool.false_eq_true,ite_false] at he
  intro u b
  change 16 * r * (shape (derivLayer step (transverseKernel ω)) (v.trans f) w -
    g*shape (derivLayer diagStep (transverseKernel ω)) (v.trans f) w) ≤ _
  unfold u
  linarith only [he]

variable {w : Site L ↪ X}

def gradient (d : Bool → Cell) (p : Site L) := edgeEnergy d (fun _ => 1) (fun _ => -1) p

theorem gradient_waves (h : Located d G f) (hg : G.Interior w)
    (hv : ∀ i, f (w i) = liftSite L i) (p : Site L) :
    dirichlet G (spread w (cosWave p)) + dirichlet G (spread w (sinWave p)) =
      volume L * gradient d p := by
  have he (u) : dirichlet G u = edgeForm G (fun _ => 1) (fun _ => -1) u :=
    sum_congr rfl fun e _ => by ring
  rw [he,he]
  exact edge_waves h hg hv _ _ p

theorem wave_response (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : Minimizer (1/2) K g ω) (p : Site L) (r : ℝ) :
    16 * r * (fejer (laplace (transverseKernel ω)) p -
      g*fejer (derivLayer diagStep (transverseKernel ω)) p) ≤
      layerEnergy ω (1/2) K step p + g * layerEnergy ω (-(1/2)) K diagStep p +
      r^2 * (gradient step p - g * gradient diagStep p) := by
  obtain ⟨s,hs,w,_,hp,hi,_,_⟩ := cover (liftSite L) (liftSite L) false
  have : Nonempty s := hs.to_subtype
  have hv : ∀ i, inPatch s (w i) = liftSite L i := hi
  have he (u) := response_energy hp hk hg hu hw u r
  have hi : ⇑(w.trans (inPatch s)) = ⇑(liftSite L) := funext hv
  have hb := add_le_add (he (cosWave p)) (he (sinWave p))
  simp only [hi] at hb
  have ha := osc_waves hw.1 hp hv p (1/2) K g
  have hd := gradient_waves (d:=step) hp.nearest hp.full hv p
  have hf := gradient_waves hp.diagonal hp.corners hv p
  apply le_of_mul_le_mul_right _ (volume_pos L)
  rw [mul_assoc,sub_mul,mul_assoc g,fejer_form,fejer_form]
  change _*((shape (laplace (transverseKernel ω)) (liftSite L) (cosWave p) +
    shape (laplace (transverseKernel ω)) (liftSite L) (sinWave p)) -
    g*(shape (derivLayer diagStep (transverseKernel ω)) (liftSite L) (cosWave p) +
    shape (derivLayer diagStep (transverseKernel ω)) (liftSite L) (sinWave p))) ≤ _
  linear_combination hb + ha + r^2*hd - g*r^2*hf

end Sharp
end FrustratedXXZ
