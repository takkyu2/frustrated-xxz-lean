module

public import XXZ.Torque

/-!
# Cancellation of the stationary spin current at the selected state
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

theorem Probe.silent_zero (ha : Probe d A) (h : Minimizes t K μ ω) (hs : Silent t K μ ω A) :
    residue t K μ A ω = 0 := by
  apply tendsto_nhds_unique (residue_limit h ha.patch)
  obtain ⟨p,hp,he,hh⟩ := (ha.realizes h).select (full_positive h ha.patch)
  let F (n : ℕ) := actP t K μ (p n) A
  have hn : Cheap t K μ ω F := by
    refine ⟨fun n => ha.patch.act _ _ _ _,⟨2*(full t K μ ω A 1 + 1),?_,fun n => ?_⟩,?_⟩
    · have := (integral_spec ha.patch h).nn; positivity
    · exact (size_act _ _ _ _ _ _ h ha.patch).le.trans (hp n)
    exact he.congr (fun n => full_shift h ha.patch _)
  have hf : Tendsto (fun n => full t K μ ω A (p n)) atTop (𝓝 0) := hs _ hn
  simpa only [sub_add_cancel,add_zero] using! hh.add hf

theorem read_x (hw : Minimizes t K μ ω) (i : Cell) :
    measureAt t K μ ω (exciter true i) = transverse ω := by
  have hh (d) : ω [(i,d)] = ω [(0,d)] := by simpa [relabel] using hw.1.2 i [(0,d)]
  simp [exciter,letter_eq,read_chain hw,hh,transverse]

theorem read_n (hw : Minimizes t K μ ω) (i : Cell) :
    measureAt t K μ ω (occ i) = rho ω := by
  rw [occ,read_letters hw]
  simpa [rho,relabel] using congrArg Complex.re (hw.1.2 i [(0,true),(0,false)])

theorem read_z (hw : Minimizes t K μ ω) (i : Cell) :
    measureAt t K μ ω (axial i) = 2*rho ω - 1 := by
  have he : letter i false * letter i true + occ i = 1 :=
    funext fun L => funext fun x => anti_commute (shiftMap L x i)
  rw [axial,eq_sub_of_add_eq he,map_sub,map_sub,patch_unit hw,read_n hw]
  ring

theorem insert_zero (hr : Region t (2*t) μ) (hη : Minimizes t (2*t) μ η)
    (hm : transverse η = M t (2*t) μ) (e : Bool) (hb : b + c = larmor t μ) :
    residue t (2*t) μ (inserted false e b c) (turnY η) = 0 := by
  apply (insert_probe _ _ _).silent_zero (turn_min hη)
  apply Silent.from_phase (turn_min hη) Complex.norm_I (A := inserted true e b c)
  · have he : phase Complex.I (turnY η) = η := by
      have hh := rotate_inv (fun _ : Cell => -Complex.I) (fun _ => by simp) η
      simpa [turnY,phase] using hh
    rw [he]
    apply centered_silent hr hη hm (spin_insert _ _ _).second
    rw [inserted,map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      current_mean hr hη hm,read_x hη,read_x hη,← hb]
    ring
  have hs : Spin (spinCurrent true e) (spinCurrent false e) :=
    ((Spin.letter_pair 0 true).right (axial_real _) (axial_turn _)).plus
      ((Spin.letter_pair _ true).left (axial_real _) (axial_turn _))
  have hu : Spin (inserted true e b c) (inserted false e b c) :=
    hs.sub (((Spin.letter_pair 0 true).scale b).plus ((Spin.letter_pair _ true).scale c))
  simpa using hu.move Complex.I Complex.norm_I

end Iso

end XY.Square.Pulse
