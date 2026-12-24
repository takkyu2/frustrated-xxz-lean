module

public import J1J2.SurfaceFlow

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace Surface

variable {L : ℕ} {t K g : ℝ} {ω : State} {ψ : Wave (Site L)}

open TorusWindow

variable {N : ℕ → ℕ} {G D Y : ℕ → ℝ} {φ : ∀ n, Wave (Site (N n))} {a : Bool}

def spectral (L : ℕ) (g K : ℝ) := SpinHamiltonian.floor L g K / volume L

theorem spectral_eq (h : Even (L+3)) (g : ℝ) : spectral L g = FiniteSweep.level L g :=
  funext fun _ => SpinHamiltonian.density h _ _

theorem spectral_cost (h : Even (L+3)) (g K : ℝ) :
    |spectral L g K - energyDensity g K| ≤ (1+|K|)*(4+8*|g|)/((L:ℝ)+3) := by
  rw [spectral_eq h]
  exact uniform K g L

theorem spectral_separation {d : ℝ} (he : Even (L+3)) (hd : 0 < d) (hu : d ≤ 1)
    {ξ : Wave (Site L)} (hp : TorusGround (1/2) (1-d) g ψ) (hq : TorusGround (1/2) (1+d) g ξ) :
    jump g - 8*(4+8*|g|)/(((L:ℝ)+3)*d) ≤
      slope (spectral L g) (1-d) 1 - slope (spectral L g) 1 (1+d) ∧
    slope (spectral L g) (1-d) 1 - slope (spectral L g) 1 (1+d) ≤
      response g ψ - response g ξ := by
  rw [spectral_eq he]
  exact separation he hd hu hp hq

theorem limits {ξ : ∀ n, Wave (Site (N n))} (hg : 0 ≤ g) (hu : g < 1/2)
    (hn : Tendsto N atTop atTop) (hd : Tendsto D atTop (𝓝 0))
    (hs : Tendsto (fun n => ((N n:ℝ)+3)*D n) atTop atTop)
    (h : ∀ n, Even (N n+3) ∧ 0 < D n ∧ D n ≤ 1 ∧
      TorusGround (1/2) (1-D n) g (φ n) ∧ TorusGround (1/2) (1+D n) g (ξ n)) :
    Tendsto (fun n => slope (spectral (N n) g) (1-D n) 1) atTop (𝓝 (leftRate g)) ∧
    Tendsto (fun n => slope (spectral (N n) g) 1 (1+D n)) atTop (𝓝 (rightRate g)) ∧
    Tendsto (fun n => response g (φ n)) atTop (𝓝 (leftRate g)) ∧
    Tendsto (fun n => response g (ξ n)) atTop (𝓝 (rightRate g)) := by
  have l : Boxes N φ (fun _ => 1/2) (fun n => shift false (D n)) (fun _ => g) :=
    ⟨hn,fun n => (h n).1,fun _ => by norm_num,fun n => sub_nonneg.mpr (h n).2.2.1,
      fun _ => hg,fun _ => hu,fun n => (h n).2.2.2.1⟩
  have r : Boxes N ξ (fun _ => 1/2) (fun n => shift true (D n)) (fun _ => g) :=
    ⟨hn,fun n => (h n).1,fun _ => by norm_num,
      fun n => add_nonneg zero_le_one (h n).2.1.le,fun _ => hg,fun _ => hu,fun n => (h n).2.2.2.2⟩
  have hl := readout l hd tendsto_const_nhds hs (fun n => (h n).2.1) tendsto_const_nhds
  have hr := readout r hd tendsto_const_nhds hs (fun n => (h n).2.1) tendsto_const_nhds
  refine ⟨hl.1.congr fun n => ?_,hr.1.congr fun n => ?_,hl.2,hr.2⟩
  · rw [spectral_eq (h n).1,slope_comm _ (1-D n)]
    rfl
  rw [spectral_eq (h n).1]
  rfl

end Surface
end FrustratedXXZ
