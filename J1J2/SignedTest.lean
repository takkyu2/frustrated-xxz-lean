module

public import J1J2.PackedForm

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

def drive (G : Instrument.Graph X E) (D : Instrument.Graph X F) (f : X ↪ Cell)
    (g : ℝ) (u : X → ℝ) (r : ℝ) := channel G f u r - (g:ℂ) • channel D f u r

def price (G : Instrument.Graph X E) (D : Instrument.Graph X F)
    (g : ℝ) (u : X → ℝ) (r : ℝ) := r^2/2 * (dirichlet G u - g*dirichlet D u)

theorem drive_adj (G : Instrument.Graph X E) (D : Instrument.Graph X F) (f : X ↪ Cell)
    (g : ℝ) (u : X → ℝ) (r : ℝ) : (drive G D f g u r)ᴴ = drive G D f g u r := by
  simp only [drive,channel,conjTranspose_sub,conjTranspose_smul,response_adj,
    Complex.star_def,Complex.conj_ofReal]

theorem packed_payment (h : Patch G D f v) (hi : Function.Injective (project L ∘ f))
    (s : Finset (Site L)) (hs : Separated (reduction L f hi) s) (hm : mass ψ = 1)
    (w : U → ℝ) (g r a : ℝ) :
    let j := reduction L f hi
    let u := spread v w
    let b := packed j s u
    (ev ψ (∑ z ∈ s, extendOp (tr j z) (stimulus
      (drive G D f g u r) (price G D g u r) a))).re =
      (a*r)^2/2 * dirichletForm g b b - a*r*dirichletForm g b (Mirror.px ψ) := by
  intro j u b
  have ht : ∀ z e, tr j z (G.tip e) = tr j z (G.site e) +
      project L (step (G.axis e)) := G.copy f h.nearest hi
  have hd : ∀ z e, tr j z (D.tip e) = tr j z (D.site e) +
      project L (diagStep (D.axis e)) := by
    intro z e
    change z + project L (f (D.tip e)) = z + project L (f (D.site e)) + _
    rw [h.diagonal e,project_add,add_assoc]
  dsimp only [b,u]
  simp only [stimulus,drive,extend_sub,extend_smul,extend_one,sum_sub_distrib,
    ← Finset.smul_sum,ev_sub,ev_smul,Complex.sub_re,Complex.re_ofReal_mul,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,dirichletForm]
  rw [packed_linear h.full f ht,packed_linear h.corners f hd,packed_square h.full hs ht,
    packed_square h.corners hs hd]
  simp only [ev_sum,ev_one,hm,Complex.ofReal_one,Complex.re_sum,Complex.one_re,price]
  simp only [sum_const,nsmul_eq_mul]
  ring

theorem allowed (h : Patch G D f v) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (w : U → ℝ) (r a : ℝ) :
    Admissible (1/2) K g f (stimulus (drive G D f g (spread v w) r)
      (price G D g (spread v w) r) a) := by
  intro L hL hi s hs
  apply Lower.normalize
  intro ψ hm
  have he := sharp_le hg hu.le hk (packed (reduction L f hi) s (spread v w)) ψ (a*r)
  obtain ⟨φ,hφ,hh⟩ := gaussian hL (by norm_num : (0:ℝ) ≤ 1/2) hk hg hu hm
  rw [ev_add,Complex.add_re,packed_payment h hi s hs hm,residual,ev_sub,Complex.sub_re,
    ev_smul,ev_one,hm,Complex.ofReal_one,mul_one,Complex.ofReal_re,boxH_ev]
  linarith only [he,hh,box_lower hφ (1/2) K g]

theorem energy [Nonempty X] (h : Patch G D f v) (hk : 0 ≤ K) (hg : 0 ≤ g)
    (hu : g < 1/2) (hw : Minimizer (1/2) K g ω) (w : U → ℝ) (r : ℝ) :
    let u := spread v w
    let B := mode (Instrument.spin false f) u
    4 * readout ω f (B * drive G D f g u r) ≤
      readout ω f (osc B (patchH G D (1/2) K g)) + 2*price G D g u r := by
  intro u B
  apply observe hw.1 (drive_adj ..) (mode_adj (spin_adj false f) _)
  apply infinitesimal
  intro a
  have he := patch_test hw h (wiggle (mode (Instrument.spin false (v.trans f)) w) a)
    (allowed h hk hg hu w r a)
  rw [wiggle,extend_add,extend_one,extend_smul,extend_mode _ _ _ _ (extend_spin _ _ _)] at he
  exact he

end Sharp
end FrustratedXXZ
