module

public import J1J2.Weighted

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {L : ℕ} {X U E F : Type} [Fintype X] [Fintype U] [Fintype E] [Fintype F]
  {t K g : ℝ} {ω : State} {f : X ↪ Cell} {G : Instrument.Graph X E} {D : Instrument.Graph X F} {v : U ↪ X}
  {d : Bool → Cell}

theorem incidence_sum (z : E ↪ X × Bool) (hv : ∀ i a, ∃ e, z e = (v i,a))
    (u : U → ℝ) (R : X → Bool → ℝ → ℝ) (hr : ∀ i a, R i a 0 = 0) :
    ∑ e, R (z e).1 (z e).2 (spread v u (z e).1) =
      ∑ i, ∑ a, R (v i) a (u i) := by
  let val (p : X × Bool) := R p.1 p.2 (spread v u p.1)
  have he : ∑ p ∈ univ.map z, val p = ∑ p, val p := by
    apply sum_subset (subset_univ _)
    rintro ⟨i,a⟩ _ hi
    have hx : i ∉ Set.range v := by
      rintro ⟨j,rfl⟩
      obtain ⟨e,he⟩ := hv j a
      exact hi (mem_map.mpr ⟨e,mem_univ _,he⟩)
    simp only [val,spread,dite_eq_right hx,hr]
  rw [sum_map,Fintype.sum_prod_type] at he
  exact he.trans (spread_sum v u (fun i r => ∑ a, R i a r) (by simp [hr]))

omit [Fintype X] [Fintype E] in
theorem Located.tip_inj (h : Located d G f) :
    Function.Injective fun e => (G.tip e,G.axis e) := by
  intro i j he
  have ha : G.axis i = G.axis j := congrArg Prod.snd he
  have hb : G.tip i = G.tip j := congrArg Prod.fst he
  have hh := congrArg f hb
  rw [h,h,ha] at hh
  exact G.inj (Prod.ext (f.injective (add_right_cancel hh)) ha)

theorem outgoing (hv : G.Interior v) (u : U → ℝ)
    (R : X → Bool → ℝ → ℝ) (hr : ∀ i a, R i a 0 = 0) :
    ∑ e, R (G.site e) (G.axis e) (spread v u (G.site e)) =
      ∑ i, ∑ a, R (v i) a (u i) := by
  refine incidence_sum (v:=v) ⟨_,G.inj⟩ (fun i a => ?_) u R hr
  obtain ⟨e,he,ha⟩ := (hv i a).1
  exact ⟨e,Prod.ext he ha⟩

theorem incoming (h : Located d G f) (hv : G.Interior v) (u : U → ℝ)
    (R : X → Bool → ℝ → ℝ) (hr : ∀ i a, R i a 0 = 0) :
    ∑ e, R (G.tip e) (G.axis e) (spread v u (G.tip e)) =
      ∑ i, ∑ a, R (v i) a (u i) := by
  refine incidence_sum (v:=v) ⟨_,h.tip_inj⟩ (fun i a => ?_) u R hr
  obtain ⟨e,he,ha⟩ := (hv i a).2
  exact ⟨e,Prod.ext he ha⟩

theorem integration_by_parts (h : G.Lattice f) (hv : G.Interior v)
    (u : U → ℝ) (b : Cell → ℝ) :
    ∑ e, (spread v u (G.site e) - spread v u (G.tip e)) *
      (b (f (G.site e)) - b (f (G.tip e))) =
    4 * ∑ i, u i * laplace b (f (v i)) := by
  have h1 := outgoing hv u (fun i a r => r * (b (f i) - b (f i + step a))) (by simp)
  have h2 := incoming (d:=step) h hv u (fun i a r => r * (b (f i - step a) - b (f i))) (by simp)
  unfold Instrument.Graph.Lattice at h
  rw [show (∑ e, (spread v u (G.site e) - spread v u (G.tip e)) *
      (b (f (G.site e)) - b (f (G.tip e)))) =
    (∑ e, spread v u (G.site e) * (b (f (G.site e)) - b (f (G.site e)+step (G.axis e)))) -
    (∑ e, spread v u (G.tip e) * (b (f (G.tip e)-step (G.axis e)) - b (f (G.tip e)))) by
      simp only [h,add_sub_cancel_right,sub_mul,sum_sub_distrib]]
  rw [h1,h2,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by simp only [Fintype.sum_bool,laplace]; ring


def scaledGradient (G : Instrument.Graph X E) (u : X → ℝ) (r : ℝ) (e : E) :=
  r * (u (G.site e)-u (G.tip e))

theorem gradient_response (q : Bool) (hv : G.Interior v) (h : G.Lattice f)
    (hw : TI ω) (u : U → ℝ) (r t K : ℝ) :
    readout ω f (mode (spin q f) (spread v u) *
      response q G f t K (scaledGradient G (spread v u) r)) =
    weight q t K * r * 4 * shape (laplace (kernel q ω)) (v.trans f) u := by
  rw [mode_spread]
  simp only [readout,response,sum_mul,mul_sum,moment_sum,Complex.re_sum,shape]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hh (b c : X) : (moment (pull f ω) (spin q f b * spin q f c)).re =
      kernel q ω (f c - f b) := spin_kernel q hw f b c
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,moment_smul,moment_sub,
    Complex.re_ofReal_mul,Complex.sub_re,hh,Function.Embedding.trans_apply,scaledGradient]
  have ht (x) : laplace (fun y => kernel q ω (y - f (v i))) x =
      laplace (kernel q ω) (x-f (v i)) := by
    simp only [laplace,sub_right_comm,add_sub_right_comm]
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

def dirichlet (G : Instrument.Graph X E) (u : X → ℝ) :=
  ∑ e, (u (G.site e) - u (G.tip e))^2

theorem response_energy [Nonempty X] (q : Bool) (h : Patch G D f v)
    (ht : 0 ≤ t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g ≤ 1/2) (hw : Minimizer t K g ω)
    (u : U → ℝ) (r : ℝ) :
    16 * weight q ((1-2*g)*t) ((1-2*g)*K) * r * shape (laplace (kernel q ω)) (v.trans f) u ≤
      readout ω f (osc (mode (spin q f) (spread v u)) (patchH G D t K g)) +
        weight q ((1-2*g)*t) ((1-2*g)*K) * r^2 * dirichlet G (spread v u) := by
  let w := scaledGradient G (spread v u) r
  have he := patch_variation ht hk hg hu hw h (mode (spin q (v.trans f)) u)
    (horizontal q w) (vertical q G f w)
  rw [response_eq q h.nearest,bill_eq,extend_mode _ _ _ _ (extend_spin _ _ _)] at he
  have ho := observe hw.1 (response_adj ..) (mode_adj (spin_adj q f) _) he
  unfold w at ho
  rw [gradient_response q h.full h.nearest hw.1] at ho
  simp only [scaledGradient, mul_pow, ← mul_sum] at ho
  unfold dirichlet
  linarith only [ho]

end FrustratedXXZ
