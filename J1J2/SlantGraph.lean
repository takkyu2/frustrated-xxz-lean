module

public import J1J2.SlantPatch
public import J1J2.SharpGraph

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Slant

open XY XY.Square XY.Square.Instrument XY.Square.Switch Neel Finset Matrix

variable {ω η : State} {k : Cell → ℝ} {I O : Type} [Fintype I] [Fintype O]

variable {X E : Type} [Fintype X] [Fintype E] {G : Instrument.Graph X E} {f : X ↪ Cell}

def slope (k : Cell → ℝ) (a : Bool) (i : I ↪ Cell) (j : O ↪ Cell)
    (u : I → ℝ) (w : O → ℝ) :=
  ∑ x, ∑ y, u x*w y*(k (j y - i x) - k (j y + diagStep a - i x))

theorem test (hg : G.Lattice f) (hw : TI ω) (a : Bool)
    (i : I ↪ Cell) (j : O ↪ Cell) (u : I → ℝ) (w : O → ℝ)
    (v : I ↪ X) (p : O × Bool ↪ E) (hi : ∀ x, f (v x) = i x)
    (hj : ∀ z, f (G.site (p z)) = j z.1 + base a z.2)
    (ha : ∀ z, G.axis (p z) = z.2) :
    readout ω f (mode (spin false f) (spread v u) *
      response false G f (1/2) 1 (spread p (wire a w))) =
      slope (kernel false ω) a i j u w := by
  rw [mode_spread,response_spread]
  simp only [readout,sum_mul,mul_sum,moment_sum,Complex.re_sum,slope]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  have hh (b c : X) : (moment (pull f ω) (spin false f b * spin false f c)).re =
      kernel false ω (f c - f b) := spin_kernel false hw f b c
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,moment_smul,moment_sub,
    Complex.re_ofReal_mul,Complex.sub_re,hh,hg _,hj,hi,ha,wire]
  norm_num only [Instrument.weight,Bool.false_eq_true,ite_false,one_mul]
  rw [← increments a (i x) (j y) (u x) (w y)]
  exact sum_congr rfl fun _ _ => by ring

theorem bilinear (h : Top (1/2) η) (a : Bool)
    (i : I ↪ Cell) (j : O ↪ Cell) (u : I → ℝ) (w : O → ℝ) :
    4 * slope (kernel false (XY.phase Complex.I η)) a i j u w ≤
      4 * Sharp.total η * (∑ x, (u x)^2) + 2*∑ y, (w y)^2 := by
  obtain ⟨s,hs,v,p,hv,hi,hj,ha⟩ := plot a i j
  have : Nonempty s := hs.to_subtype
  have he := Sharp.response_estimate h (grid_lattice s) hv u (spread p (wire a w))
  rw [test (grid_lattice s) (Sharp.minimizer h).1 a i j u w v p hi hj ha,
    spread_square,wire_norm] at he
  exact he

end FrustratedXXZ.Slant
