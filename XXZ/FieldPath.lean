module

public import XXZ.MidCurrent
public import XXZ.SkewCompare

/-!
# Propagation of the transverse contact from bonds to arbitrary separations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

open Spectral
variable {z : ℂ} {D E : Spot}

variable {e : Bool} {f : Curve}

theorem diff_mass (hw : Minimizes t K μ ω) (d : Bool) (i j : Cell) :
    size t K μ ω (diff d i j) = 2 - 2 * dot t K μ ω (exciter d i) (exciter d j) := by
  have hh := dot_sym hw (drive d i).patch (drive d j).patch
  have hx := size_exciter hw d i
  have hy := size_exciter hw d j
  unfold size at *
  rw [diff,dot_sub,dot_diff,dot_diff]
  linarith only [hh,hx,hy]

theorem diff_move (hw : Minimizes t K μ ω) (i j : Cell) :
    size t K μ ω (diff true i (i+j)) = size t K μ ω (diff true 0 j) := by
  have he (a b : Bool) : ω [(i,a),(i+j,b)] = ω [(0,a),(j,b)] := by
    simpa [relabel] using hw.1.2 i [(0,a),(j,b)]
  rw [diff_mass hw,diff_mass hw,excite_dot hw,excite_dot hw,he,he,he,he]

def SameMass (t K μ : ℝ) (ω η : State) (i j : Cell) :=
  size t K μ ω (diff true i j) = size t K μ η (diff true i j)

theorem SameMass.refl (t K μ : ℝ) (ω η : State) (i : Cell) : SameMass t K μ ω η i i := by
  simp [SameMass,diff,size,dot]

theorem SameMass.flip (h : SameMass t K μ ω η i j) : SameMass t K μ ω η j i := by
  have he : diff true j i = (-1:ℝ) • diff true i j := by simp [diff]
  simp only [SameMass,he,size_scale]
  rw [show size _ _ _ _ _ = _ from h]

theorem SameMass.trans (h₁ : SameMass t K μ ω η i j) (h₂ : SameMass t K μ ω η j k)
    (hr : Region t K μ) (hw : AlignedState t K μ ω)
    (hη : Minimizes t K μ η) (hm : transverse η = M t K μ) : SameMass t K μ ω η i k := by
  have he (θ : State) := parallelogram t K μ θ (diff true i j) (diff true j k)
  have hp : diff true i j + diff true j k = diff true i k := sub_add_sub_cancel _ _ _
  simp only [hp] at he
  apply le_antisymm _ (lower_mass hr hw hη hm i k)
  unfold SameMass at *
  linarith only [he ω,he η,h₁,h₂,lower_bend hr hw hη hm i j k]

theorem step_mass (hr : Region t (2*t) μ) (hn : μ ≠ 4*t)
    (hw : AlignedState t (2*t) μ ω) (hη : Minimizes t (2*t) μ η)
    (hm : transverse η = M t (2*t) μ) (i : Cell) (e : Bool) :
    SameMass t (2*t) μ ω η i (i+step e) := by
  have he := field_step hr hn hw hη hm e
  have hs := spin_diff false 0 (step e)
  rw [hs.turned_size hw,hs.turned_size (top_aligned hr hη hm)] at he
  rw [SameMass,diff_move hw.minimum,diff_move hη]
  exact le_antisymm he (lower_mass hr hw hη hm _ _)

theorem path_mass (hr : Region t (2*t) μ) (hn : μ ≠ 4*t)
    (hw : AlignedState t (2*t) μ ω) (hη : Minimizes t (2*t) μ η)
    (hm : transverse η = M t (2*t) μ) (i j : Cell) :
    SameMass t (2*t) μ ω η i j := by
  let F := SameMass t (2*t) μ ω η i
  have hf (d k) : F (k+step d) = F k := by
    have hh := step_mass hr hn hw hη hm k d
    apply propext
    exact ⟨fun h => SameMass.trans h hh.flip hr hw hη hm,
      fun h => SameMass.trans h hh hr hw hη hm⟩
  change F j
  rw [constant_of_steps F hf j,← constant_of_steps F hf i]
  exact SameMass.refl ..

end Iso

end XY.Square.Pulse
