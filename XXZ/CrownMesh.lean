module

public import XXZ.CrownCircle

/-!
# Positive discrete time evolution and its fixed-box limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crown

open Walls Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {σ τ : Config (Site L)} {e : Edge L}


abbrev Letter (L : ℕ) := Option (Record L)

def mass (t K δ : ℝ) : Letter L → ℝ
  | none => 1
  | some m => δ * rate t K m

def localOp : Letter L → Op (Site L)
  | none => 1
  | some m => stamp m

def mesh (t K δ : ℝ) (L : ℕ) : Op (Site L) :=
  ∑ l : Letter L, (mass t K δ l : ℂ) • localOp l

theorem mesh_eq (t K β s : ℝ) (L : ℕ) :
    mesh t K (s*β) L = 1 + s • ((β:ℂ) • evolution t K L) := by
  rw [mesh,Fintype.sum_option]
  simp only [mass,localOp,Complex.ofReal_one,one_smul,evolution,Finset.smul_sum,
    smul_smul,Complex.ofReal_mul,← smul_assoc,Complex.real_smul,mul_assoc]

theorem mesh_limit (t K β : ℝ) (L : ℕ) :
    Tendsto (fun n => (mesh t K (Disk.dt n * β) L)^n) atTop (𝓝 (raw t K β L)) := by
  simp_rw [mesh_eq]
  refine Disk.product_limit (f:=fun s : ℝ => 1 + s • ((β:ℂ) • evolution t K L))
    (x:=(β:ℂ) • evolution t K L) ?_ (by simp)
  simpa only [one_smul] using!
    ((hasDerivAt_id' (0:ℝ)).smul_const ((β:ℂ) • evolution t K L)).const_add (1:Op (Site L))

def tiled (t K h β : ℝ) (L n : ℕ) :=
  ∑ σ : Config (Site L), ((mesh t K (Disk.dt n * β) L ^ n) σ σ).re *
    Real.exp (β*h*particle σ)

theorem tiled_limit (t K h β : ℝ) (L : ℕ) :
    Tendsto (tiled t K h β L) atTop (𝓝 (moment t K h β L)) := by
  unfold tiled moment
  apply tendsto_finsetSum
  intro σ _
  apply Tendsto.mul_const
  exact (Complex.continuous_re.comp
    (show Continuous (fun A : Op (Site L) => A σ σ) from
      continuous_apply_apply _ _)).continuousAt.tendsto.comp (mesh_limit t K β L)

end XY.Square.Crown
