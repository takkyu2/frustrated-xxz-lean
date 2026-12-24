module

public import XXZ.TimeGate
public import XXZ.BoardCone

/-!
# Staggered spin rotation of the longitudinal axis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}


def color (L : ℕ) (i : Site L) := stagger (liftSite L i)

theorem color_unit (i : Site L) : color L i * color L i = 1 := stagger_unit _

theorem color_project (hl : Even (L+3)) (i : Site L) (x : Cell) :
    color L (i+project L x) = color L i * stagger x := by
  obtain ⟨y,hy⟩ := same (show project L (liftSite L (i+project L x)) =
    project L (liftSite L i+x) by rw [project_add,lifted,lifted])
  simp only [color,hy,stagger_add,even_sign hl,one_mul]

theorem color_step (hl : Even (L+3)) (i : Site L) (d : Bool) :
    color L (i+project L (step d)) = -color L i := by
  rw [color_project hl,stagger_step,mul_neg_one]

structure Bridge (U : Op (Site L)) : Prop where
  gate : IsGate U
  fixed : ∀ i d, act U (Iso.edge i (i+project L (step d))) = Iso.edge i (i+project L (step d))
  turn : ∀ i, act U (vertical i) = (color L i : ℂ) • Wsite i

theorem phase_letter {g : X → ℂ} (hg : ∀ i, ‖g i‖ = 1) (i : X) :
    act (Time.phases g) (ladder i false) = g i • ladder i false ∧
    act (Time.phases g) (ladder i true) = conj (g i) • ladder i true := by
  constructor
  · simpa [wordPhase] using phase_right hg [(i,false)]
  simpa [wordPhase] using phase_right hg [(i,true)]

theorem bridge (hl : Even (L+3)) : ∃ U : Op (Site L), Bridge U := by
  let a := Real.sqrt (1/2)
  have ha : a^2 = 1/2 := Real.sq_sqrt (by norm_num)
  obtain ⟨R,hr⟩ := rotation (Site L) (show a^2 + a^2 = 1 by linarith)
  let f (i : Site L) := (color L i : ℂ)
  let g := fun _ : Site L => Complex.I
  have hf (i) : ‖f i‖ = 1 := sign_unit _
  have hg (i) : ‖g i‖ = 1 := Complex.norm_I
  have hv := phase_gate hf
  refine ⟨_,hv.mul (hr.gate.mul (hv.mul (phase_gate hg))),?_,?_⟩
  · intro i d
    have he : conj (f i) * f (i+project L (step d)) = -1 := by
      simp only [f,Complex.conj_ofReal,← Complex.ofReal_mul,color_step hl,
        mul_neg,color_unit,Complex.ofReal_neg,Complex.ofReal_one]
    rw [act_comp,(flip_edge hf he).1,act_comp,rotate_reflected hr (neighbor_ne L i d),
      act_comp,(flip_edge hf he).2,phase_edge Complex.norm_I]
  intro i
  have hh : act (Time.phases f) (vertical i) = vertical i := by
    rw [vertical,two_smul,act_sub,act_add,phase_num hf,hv.one]
  have hu : act (Time.phases f) (horizontal i) = f i • horizontal i := by
    rw [horizontal,act_add,(phase_letter hf i).1,(phase_letter hf i).2,
      show conj (f i) = f i from Complex.conj_ofReal _,smul_add]
  have hi : act (Time.phases g) (horizontal i) = Wsite i := by
    rw [horizontal,act_add,(phase_letter hg i).1,(phase_letter hg i).2]
    simp [g,Complex.conj_I,Wsite,sub_eq_add_neg]
  have hs : Neel.sine a a = 1 := by unfold Neel.sine; nlinarith
  rw [act_comp,hh,act_comp,hr.z,hs,Neel.cosine,sub_self,Complex.ofReal_zero,
    zero_smul,add_zero,Complex.ofReal_one,one_smul,act_comp,hu,act_smul,hi]

end Axis

end XY.Square.Pulse
