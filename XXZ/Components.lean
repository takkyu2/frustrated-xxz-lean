module

public import XXZ.Pushed

/-!
# Uniform transverse and staggered longitudinal spin components
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Matrix
variable {X E I : Type} [Fintype X] [Fintype E] [Fintype I] {ω : State} {t K : ℝ}
  {f : X ↪ Cell} {G : Graph X E}

def spin (q : Bool) (f : X ↪ Cell) (i : X) : Op X :=
  if q then (stagger (f i):ℂ) • spinZ i else spinX i

def weight (q : Bool) (t K : ℝ) := if q then K else 2*t
def strength (q : Bool) (t K : ℝ) := if q then 16*t else 2*(2*t+K)

def transverseKernel (ω : State) (x : Cell) :=
  ((ω [(0,true),(x,true)] + ω [(0,true),(x,false)] +
        (ω [(0,false),(x,true)] + ω [(0,false),(x,false)])).re) / 4

def kernel (q : Bool) (ω : State) := if q then checker ω else transverseKernel ω

theorem spin_adj (q : Bool) (f : X ↪ Cell) (i : X) : (spin q f i)ᴴ = spin q f i := by
  cases q <;> simp [spin,spin_adjoint,conjTranspose_smul,x_adj]

theorem extend_spin (v : I ↪ X) (q : Bool) (f : X ↪ Cell) (i : I) :
    extendOp v (spin q (v.trans f) i) = spin q f (v i) := by
  cases q <;> simp only [spin,ite_true,Bool.false_eq_true,ite_false,extend_x,extend_z,extend_smul,
    Function.Embedding.trans_apply]

theorem x_kernel (h : TI ω) (f : X ↪ Cell) (i j : X) :
    readout ω f (spinX i * spinX j) = transverseKernel ω (f j - f i) := by
  have hw (a b : Bool) : moment (pull f ω) (ladder i a * ladder j b) =
      ω [(0,a),(f j - f i,b)] := by
    have he := (h.1.valid.rep f).word [(i,a),(j,b)]
    simp only [wordOp_cons,wordOp_nil,mul_one,pull_apply,relabel_cons,relabel_nil] at he
    rw [he]
    simpa only [relabel_cons,relabel_nil,add_zero,add_sub_cancel] using
      h.2 (f i) [(0,a),(f j - f i,b)]
  simp only [readout,spinX,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
    moment_smul,moment_add,hw,transverseKernel,Complex.add_re,Complex.re_ofReal_mul]
  ring

theorem spin_kernel (q : Bool) (h : TI ω) (f : X ↪ Cell) (i j : X) :
    readout ω f (spin q f i * spin q f j) = kernel q ω (f j - f i) := by
  cases q
  · exact x_kernel h f i j
  · change readout ω f (((stagger (f i)):ℂ) • spinZ i * ((stagger (f j)):ℂ) • spinZ j) =
      checker ω (f j - f i)
    rw [checker_diff h,checker_formula h,readout,Matrix.smul_mul,Matrix.mul_smul,
      moment_smul,moment_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul,spinZ_pair h]
    ring

theorem kernel_pos (q : Bool) (h : TI ω) : Gram.IsKernel (kernel q ω) := by
  intro F
  let f := inPatch F
  refine ⟨_,spin q f,h.1.valid.rep f,fun i j => ?_⟩
  rw [spin_adj]
  exact spin_kernel q h f i j

theorem graph_budget (q : Bool) (hg : G.Lattice f) (h : TI ω) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (r : X → ℝ) :
    readout ω f (osc (mode (spin q f) r) (localH G t K (2*K))) ≤
      strength q t K * ∑ i, (r i)^2 := by
  cases q
  · have he := graph_bound r (c := (2*t+K)/2) (by positivity) hg
      (fun _ _ hne => x_osc_bound h ht hk r hne)
    rwa [show 4*((2*t+K)/2) = strength false t K by simp only [strength,ite_false,Bool.false_eq_true]; ring] at he
  · let w i := r i * stagger (f i)
    have he : mode (spin true f) r = mode spinZ w := by
      simp only [mode,spin,ite_true,smul_smul,w,Complex.ofReal_mul]
    have hw (i) : w i ^ 2 = (r i)^2 := by unfold w; rw [mul_pow, sq (stagger _),stagger_unit, mul_one]
    rw [he]
    have hx := graph_bound w (c := 4*t) (by positivity) hg
      (fun i j _ => z_osc_bound h ht K (2*K) w i j)
    simp only [hw,show 4*(4*t) = strength true t K by simp only [strength,ite_true]; ring] at hx
    exact hx

end XY.Square.Instrument
