module

public import J1J2.MosaicDyad

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {ω : State} {K t g : ℝ}


open Diamond Stencil TorusFee TorusFee.Harmonic Auxiliary

variable {w r : ℕ}


namespace Grid

variable (c : Grid w) (b : Fin d → Rod)

def linear (u : Fin (Count w) → ℝ) (v : Fin d → ℝ)
    (ω : State) (θ : Fin 8) :=
  ∑ i, v i * c.crossAt (b i) u ω θ

def quadratic (v : Fin d → ℝ) (ω : State) (θ : Fin 8) :=
  ∑ i, ∑ j, v i * v j * noise (pull (place θ) ω) (b i) (b j)

theorem linear_sum (hw : TI ω) (u : Fin (Count w) → ℝ) (v : Fin d → ℝ) :
    (∑ θ, c.linear b u v ω θ)/8 =
      ∑ i, v i * (-u (c.addr (b i).src) * signal ω (b i).xx +
        u (c.addr (b i).dst) * signal ω (b i).zz) := by
  rw [linear_sum_aux]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,mul_div_assoc,Grid.cross_mean,x_signal hw,z_signal hw]
  unfold Rod.bin
  ring
where
  linear_sum_aux : (∑ θ, c.linear b u v ω θ)/8 =
    ∑ i, (∑ θ, v i * c.crossAt (b i) u ω θ)/8 := by
      unfold linear
      rw [sum_comm,Finset.sum_div]

theorem quadratic_sum (hw : TI ω) (v : Fin d → ℝ) :
    (∑ θ, quadratic b v ω θ)/8 =
    ∑ i, ∑ j, v i * v j *
      (-( (b i).signs (b j) : ℝ)/2 * signal ω ((b i).tag.join (b j).tag)) := by
  unfold quadratic
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum,mul_div_assoc,noise_score hw]

def payoff (u : Fin (Count w) → ℝ) (v : Fin d → ℝ) (ω : State) :=
  (∑ i, v i * (-2*u (c.addr (b i).src)*signal ω (b i).xx +
    2*u (c.addr (b i).dst)*signal ω (b i).zz)) +
  ∑ i, ∑ j, v i * v j * ((b i).signs (b j) : ℝ) * signal ω ((b i).tag.join (b j).tag)

theorem payoff_eq (hw : TI ω) (u : Fin (Count w) → ℝ) (v : Fin d → ℝ) :
    c.payoff b u v ω =
      ((∑ θ, c.linear b u v ω θ) - ∑ θ, quadratic b v ω θ) / 4 := by
  have hh (a b : ℝ) : (a-b)/4 = 2*(a/8) + (-2)*(b/8) := by ring
  rw [hh,c.linear_sum b hw,quadratic_sum b hw,payoff]
  simp only [Finset.mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem aggregate (hw : TI ω) (hb : Balanced ω)
    (u : Fin r → Fin (Count w) → ℝ) (v : Fin r → Fin d → ℝ) :
    (∑ l, c.payoff b (u l) (v l) ω) ≤
    2 * Harmonic.shell (loc w) u u (transverseKernel ω) := by
  simp only [c.payoff_eq b hw, ← sum_div, sum_sub_distrib]
  have ha := sum_le_sum (s:=univ) fun l _ =>
    sum_le_sum (s:=univ) fun θ _ => c.spoke b θ hw hb (u l) (v l)
  simp only [sum_sub_distrib] at ha
  rw [sum_comm (f:=fun l θ => shape (transverseKernel ω) (c.box θ) (u l)),
    c.shell_eq (f:=transverseKernel ω) (kernel_even (kernel_pos false hw))] at ha
  unfold linear quadratic
  linarith only [ha]

end Grid

end Mosaic
end FrustratedXXZ
