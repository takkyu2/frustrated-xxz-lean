module

public import J1J2.AntiPair
public import J1J2.FeeLimit

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Auxiliary

open TorusFee

variable {X I J U : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype U] {ω : State}
  {L : ℕ} {v : Cell → ℝ}

/-- Unnormalized squared modulus of the discrete Fourier transform of a real-valued packet. -/
def power (x : I → Cell) (a : I → ℝ) (p : Site L) :=
  ∑ i, ∑ j, a i * a j * (tone p (project L (x j - x i))).re

theorem power_eq (x : I → Cell) (a : I → ℝ) (p : Site L) :
    power x a p = (∑ i, a i * (tone p (project L (x i))).re)^2 +
      (∑ i, a i * (tone p (project L (x i))).im)^2 := by
  simp only [power,project_sub,tone_sub,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    sq,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem spectral (x : I → Cell) (a : I → ℝ) (L : ℕ) (he : ∀ x, v (-x) = v x) :
    (∑ p : Site L, power x a p * fejer v p)/volume L = shape (localAverage L v) x a := by
  simp only [power,Finset.sum_mul,mul_assoc]
  rw [div_eq_iff (volume_pos L).ne',sum_comm,shape,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,fejer_words he]
  ring

theorem packet_limit (x : I → Cell) (a : I → ℝ) (hw : TI ω) :
    Tendsto (fun L => (∑ p : Site L, power x a p * fejer (transverseKernel ω) p)/volume L)
      atTop (𝓝 (shape (transverseKernel ω) x a)) := by
  have hc : Continuous (fun v => shape v x a) := by unfold shape; fun_prop
  have hl := hc.continuousAt.tendsto.comp (localAverage_limit (kernel_le false hw))
  exact hl.congr (fun L =>
    (spectral x a L (kernel_even (kernel_pos false hw))).symm)

def gain (ω : State) (f : X ↪ Cell) (x : I → X) (l r : J → X)
    (a : U → I → ℝ) (b : U → J → ℝ) :=
  ∑ u, (coupling ω (f ∘ x) (f ∘ l) (f ∘ r) (a u) (b u) - covariance ω f l r (b u))

def packetPower (x : I → Cell) (a : U → I → ℝ) (p : Site L) :=
  ∑ u, power x (a u) p

theorem packetPower_limit (x : I → Cell) (a : U → I → ℝ) (hw : TI ω) :
    Tendsto (fun L => (∑ p : Site L, packetPower x a p * fejer (transverseKernel ω) p)/volume L)
      atTop (𝓝 (∑ u, shape (transverseKernel ω) x (a u))) := by
  apply (tendsto_finsetSum (s:=univ) fun u _ => packet_limit x (a u) hw).congr
  intro L
  simp only [packetPower,Finset.sum_mul,← sum_div]
  rw [sum_comm]

variable {w W D : ℝ → ℝ → ℝ} {k g bound t T c P : ℝ}

/-- A positive majorant of a signed weight can use the nonlocal mass
on the negative part through a finite number of skew-adjoint tests. -/
theorem dominated (h : TI ω) (f : X ↪ Cell) (x : I → X)
    (l r : J → X) (hn : ∀ j, l j ≠ r j) (a : U → I → ℝ) (b : U → J → ℝ)
    (he : ∀ {n} (p : Site n), w (gamma p) (nu p) + packetPower (f ∘ x) a p ≤ W (gamma p) (nu p))
    (hw : Tendsto (read w (transverseKernel ω)) atTop (𝓝 t))
    (hW : Tendsto (read W (transverseKernel ω)) atTop (𝓝 T)) :
    t + gain ω f x l r a b ≤ T := by
  have hg := add_le_add_right (sum_le_sum (s:=univ) fun u _ =>
    packet h f x l r hn (a u) (b u)) t
  refine le_trans hg ?_
  apply le_of_tendsto_of_tendsto (hw.add (packetPower_limit (f ∘ x) a h)) hW
  refine Eventually.of_forall fun n => ?_
  simp only [TorusFee.read,← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (volume_pos n).le
  refine sum_le_sum fun p _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (he p) (fejer_pos (kernel_positive (kernel_pos false h)) p)

/-- The volume limit has been taken before the removal of the infrared cutoff. -/
theorem order (hk : 0 ≤ k) (hg : 0 ≤ g) (hu : g < 1/2) (hc : 0 < c)
    (h : Minimizer (1/2) k g ω) (f : X ↪ Cell) (x : I → X)
    (l r : J → X) (hn : ∀ j, l j ≠ r j) (a : U → I → ℝ) (b : U → J → ℝ)
    (he : ∀ {n} (p : Site n), w (gamma p) (nu p) + packetPower (f ∘ x) a p ≤ W (gamma p) (nu p))
    (hw : Tendsto (read w (transverseKernel ω)) atTop (𝓝 t))
    (hW : Tendsto (read W (transverseKernel ω)) atTop (𝓝 T))
    (hp : Weight W) (hd : Price g bound D) (hr : Pays W D ω k g c P) :
    t + gain ω f x l r a b - P/(4*c) ≤ bx ω :=
  le_trans (sub_le_sub (dominated h.1 f x l r hn a b he hw hW) le_rfl)
    (hr.order hp hd hk hg hu hc h hW)

end Auxiliary
end FrustratedXXZ
