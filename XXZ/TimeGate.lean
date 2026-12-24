module

public import XXZ.TimeEdge

/-!
# Implementing the sphere action on even auxiliary tori
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Time

open Expansion Finset Set Matrix
open scoped Matrix.Norms.L2Operator

variable {t K μ h E r s y a b D : ℝ} {ω η : State} {u v w : Word Cell}
  {c d : Weights} {F G : ℝ → State} {P Q : TableFlow}

open Neel
variable {L : ℕ} {X : Type} [Fintype X] {g : X → ℂ} {z : ℂ}
  {R S : State → State} {U V : Op (Site L)}

open CellOrder

def action (a b : ℝ) (z : ℂ) : State → State :=
  phase z ∘ (gauge ∘ (spin a b ∘ gauge))

def Preserves (t K μ : ℝ) (U : Op (Site L)) : Prop :=
  act U (Expansion.total (field t K μ 0) L) = Expansion.total (field t K μ 0) L

theorem preserve (t : ℝ) (he : ∀ i d, act U (Pulse.Iso.edge i (i+project L (step d))) =
    Pulse.Iso.edge i (i+project L (step d))) : Preserves t (2*t) (4*t) U := by
  have hh : Expansion.total (field t (2*t) (4*t) 0) L = (-(t:ℂ)) • Pulse.Iso.edges L := by
    have hu := Pulse.Iso.base_iso t (4*t) L
    simp only [Pulse.base,Pi.neg_apply,sub_self,zero_smul,add_zero] at hu
    rw [field_total,fieldOp,Complex.ofReal_zero,zero_smul,sub_zero,neg_smul,
      Complex.coe_smul,← hu,neg_neg]
  unfold Preserves
  simp only [hh,act_smul,Pulse.Iso.edges,act_sum,he]

theorem sphere_gate (hl : Even (L+3)) (hu : a^2+b^2=1) (hz : ‖z‖ = 1) (t : ℝ) :
    ∃ U : Op (Site L), IsGate U ∧ Preserves t (2*t) (4*t) U ∧ Executes (action a b z) U := by
  obtain ⟨V,hv⟩ := rotation (Site L) hu
  let f (i : Site L) := signAt (liftSite L i)
  have hf (i) : ‖f i‖ = 1 := sign_unit _
  have hs : f ∘ project L = signAt := by
    funext x
    obtain ⟨y,hy⟩ := same (lifted (project L x))
    simp only [Function.comp_apply,f,signAt,hy,stagger_add,even_sign hl,one_mul]
  have hr := rotate_exec signAt f hf hs
  have hz' (i : Site L) : ‖z‖ = 1 := hz
  have hk := rotate_exec (fun _ => z) (fun _ : Site L => z) hz' rfl
  have hg := phase_gate hf
  refine ⟨_,(phase_gate hz').mul (hg.mul (hv.gate.mul hg)),preserve t ?_,
    hk.comp (hr.comp ((spin_exec hv).comp hr))⟩
  intro i d
  have he : conj (f i) * f (i+project L (step d)) = -1 := by
    have hy : f (i+project L (step d)) = signAt (liftSite L i+step d) := by
      simpa only [Function.comp_apply,project_add,lifted] using
        congrFun hs (liftSite L i+step d)
    rw [hy,show f i = signAt (liftSite L i) from rfl]
    simp only [signAt,Complex.conj_ofReal,← Complex.ofReal_mul,stagger_add,stagger_step,
      ← mul_assoc,stagger_unit,one_mul,Complex.ofReal_neg,Complex.ofReal_one]
  rw [act_comp,phase_edge hz,act_comp,(flip_edge hf he).1,act_comp,
    rotate_reflected hv (neighbor_ne L i d),(flip_edge hf he).2]

end Time

end XY.Square
