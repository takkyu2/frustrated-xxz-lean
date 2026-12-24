module

public import J1J2.WaveCost
public import J1J2.Exchange

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {L : ℕ} {X U E F : Type} [Fintype X] [Fintype U] [Fintype E] [Fintype F]
  {t K g : ℝ} {ω : State} {f : X ↪ Cell} {G : Instrument.Graph X E} {D : Instrument.Graph X F} {v : U ↪ X}
  {d : Bool → Cell}

/-- The components in these formulas are in the sublattice gauge. -/
def yPair (ω : State) := transverseKernel (XY.phase Complex.I ω)
def zPair (ω : State) (x : Cell) := joint ω 0 x - rho ω + 1/4

theorem read_y (h : TI ω) (f : X ↪ Cell) (i j : X) :
    readout ω f (Instrument.skewY i * Instrument.skewY j) = -yPair ω (f j - f i) := by
  have hw (a b : Bool) : moment (pull f ω) (ladder i a * ladder j b) =
      ω [(0,a),(f j - f i,b)] := by
    have he := (h.1.valid.rep f).word [(i,a),(j,b)]
    simp only [wordOp_cons,wordOp_nil,mul_one,pull_apply,relabel_cons,relabel_nil] at he
    rw [he]
    simpa only [relabel_cons,relabel_nil,add_zero,add_sub_cancel] using
      h.2 (f i) [(0,a),(f j - f i,b)]
  simp only [readout,Instrument.skewY,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
    moment_smul,moment_sub,hw,yPair,transverseKernel,Complex.sub_re,Complex.re_ofReal_mul]
  simp [phase,XY.rotate,wordPhase]
  ring

theorem read_z (h : TI ω) (f : X ↪ Cell) (i j : X) :
    readout ω f (spinZ i * spinZ j) = zPair ω (f j - f i) := by
  rw [readout,spinZ_pair h,zPair,← joint_shift h (f i) (f j-f i),add_sub_cancel]

def baseCost (ω : State) (t K : ℝ) (x : Cell) := 2*t*yPair ω x - K*zPair ω x
def waveCost (ω : State) (t K : ℝ) (x : Cell) := K*yPair ω x - 2*t*zPair ω x

theorem osc_bond (h : TI ω) (u : X → ℝ) (t K : ℝ) {i j : X} (hn : i ≠ j) :
    readout ω f (osc (mode spinX u) (piece t K (2*K) i j)) =
      baseCost ω t K (f j-f i)*(u i^2+u j^2) + 2*waveCost ω t K (f j-f i)*(u i*u j) := by
  have ha := read_y h f i j
  have hb := read_z h f i j
  unfold readout at ha hb ⊢
  rw [osc_x _ _ _ hn,moment_add,Complex.add_re,moment_smul,moment_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,ha,hb]
  unfold baseCost waveCost
  ring

theorem osc_layer (h : TI ω) (hl : Located d G f) (hd : ∀ a, d a ≠ 0)
    (u : X → ℝ) (t K : ℝ) :
    readout ω f (osc (mode spinX u) (localH G t K (2*K))) =
      edgeForm G (baseCost ω t K ∘ d) (waveCost ω t K ∘ d) u := by
  rw [osc_local,readout,moment_sum,Complex.re_sum,edgeForm]
  refine sum_congr rfl fun e _ => ?_
  have hn : G.site e ≠ G.tip e := by
    intro hh
    have hz := hl e
    rw [hh] at hz
    exact hd _ (left_eq_add.mp hz)
  have he := osc_bond (f:=f) h u t K hn
  rw [hl e,add_sub_cancel_left] at he
  exact he

def layerEnergy (ω : State) (t K : ℝ) (d : Bool → Cell) (p : Site L) :=
  edgeEnergy d (baseCost ω t K ∘ d) (waveCost ω t K ∘ d) p

variable {w : Site L ↪ X}

theorem osc_waves (h : TI ω) (hp : Patch G D f w) (hv : ∀ i, f (w i) = liftSite L i)
    (p : Site L) (t K g : ℝ) :
    readout ω f (osc (mode spinX (spread w (cosWave p))) (patchH G D t K g)) +
    readout ω f (osc (mode spinX (spread w (sinWave p))) (patchH G D t K g)) =
    volume L * (layerEnergy ω t K step p + g * layerEnergy ω (-t) K diagStep p) := by
  have he (u) : readout ω f (osc (mode spinX u) (patchH G D t K g)) =
      edgeForm G (baseCost ω t K ∘ step) (waveCost ω t K ∘ step) u +
      g*edgeForm D (baseCost ω (-t) K ∘ diagStep) (waveCost ω (-t) K ∘ diagStep) u := by
    rw [← osc_layer (f:=f) h (d:=step) hp.nearest (fun a => by cases a <;> simp [step]),
      ← osc_layer (f:=f) h hp.diagonal diagonal_ne,patchH,osc_both,readout,moment_add,moment_smul,
      Complex.add_re,Complex.re_ofReal_mul]
    rfl
  rw [he,he]
  unfold layerEnergy
  linear_combination
    edge_waves (d:=step) hp.nearest hp.full hv (baseCost ω t K ∘ step) (waveCost ω t K ∘ step) p +
    g * edge_waves hp.diagonal hp.corners hv (baseCost ω (-t) K ∘ diagStep) (waveCost ω (-t) K ∘ diagStep) p

end FrustratedXXZ
