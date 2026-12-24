module

public import XXZ.GradientChi

/-!
# Vanishing of both stationary transverse gradients at repulsive half filling
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r M R ε : ℝ}

variable {d : Bool}

variable {C : Spot}

def NoGrad (t K μ : ℝ) :=
  ∀ ω, Minimizes t K μ ω → ∀ (d : Bool) (x y : Cell),
    Silent t K μ ω (exciter d x - exciter d y)

theorem gradient_vanish (ht : 0 < t) (hk : 0 ≤ K) (h : Minimizes t K (2*K) ω)
    (x : Cell) (a : Bool) :
    Silent t K (2*K) ω (exciter true x - exciter true (x+step a)) := by
  intro F hf
  refine small_of_sq (g := fun n => fare t K (2*K) ω (F n) / t) (fun n => ?_)
    (by simpa using hf.vanishes.div_const t)
  rw [dot_sym h ((drive true x).sub (drive true (x+step a))).patch (hf.patch n)]
  exact gradient_chi ht hk h x a (hf.patch n)

theorem gradient_any (ht : 0 < t) (hk : 0 ≤ K) (h : Minimizes t K (2*K) ω)
    (x y : Cell) : Silent t K (2*K) ω (exciter true x - exciter true y) := by
  let f (i : Cell) := Silent t K (2*K) ω (exciter true i - exciter true 0)
  have he (a i) : f (i+step a) = f i := by
    apply propext
    have hh := gradient_vanish ht hk h i a
    exact ⟨fun hi => by
      unfold f at *
      simpa only [sub_add_sub_cancel] using hh.add hi,
      fun hi => by
        unfold f at *
        simpa only [sub_sub_sub_cancel_left] using hi.sub hh⟩
  have hu (i : Cell) : f i := by
    rw [constant_of_steps f he i]
    simp [f,Silent.zero]
  have hh := (hu x).sub (hu y)
  simpa only [sub_sub_sub_cancel_right] using hh

theorem noGrad_center (ht : 0 < t) (hk : 0 ≤ K) : NoGrad t K (2*K) := by
  intro ω h d x y
  cases d
  · apply Silent.from_phase h Complex.norm_I (gradient_any ht hk (h.phase Complex.norm_I) x y)
    rw [smul_sub]
    exact (Turns.exchange x).sub (Turns.exchange y)
  exact gradient_any ht hk h x y

theorem read_chain (h : Minimizes t K μ ω) (v : Word Cell) :
    measureAt t K μ ω (atWord v) = (ω v).re := by
  have hh := (sensor_spec h).2 1 v
  rw [one_smul,one_mul] at hh
  exact hh

theorem read_letters (h : Minimizes t K μ ω) (x y : Cell) (a b : Bool) :
    measureAt t K μ ω (letter x a * letter y b) = (ω [(x,a),(y,b)]).re := by
  rw [letter_eq,letter_eq,← atWord_cat,read_chain h]
  rfl

theorem exciter_unit (d : Bool) (x : Cell) : star (exciter d x) * exciter d x = 1 := by
  have ha : letter x false * letter x true + letter x true * letter x false = 1 :=
    funext fun L => funext fun i => anti_commute (shiftMap L i x)
  have hb (a : Bool) : letter x a * letter x a = 0 :=
    funext fun L => funext fun i => ladder_nilpotent _ _
  cases d <;> simp [exciter,letter_adj,add_mul,mul_add,sub_mul,mul_sub,hb] <;>
    (rw [add_comm]; exact ha)

theorem size_exciter (h : Minimizes t K μ ω) (d : Bool) (x : Cell) :
    size t K μ ω (exciter d x) = 1 := by rw [size,dot,exciter_unit,patch_unit h]

theorem excite_dot (h : Minimizes t K μ ω) (x y : Cell) :
    dot t K μ ω (exciter true x) (exciter true y) =
      (ω [(x,false),(y,false)] + ω [(x,false),(y,true)] +
       (ω [(x,true),(y,false)] + ω [(x,true),(y,true)])).re := by
  have he : star (exciter true x) = exciter true x := (drive true x).adj
  rw [dot,he]
  simp only [exciter,ite_true,add_mul,mul_add,map_add,read_letters h,Complex.add_re]
  abel

end XY.Square.Pulse
