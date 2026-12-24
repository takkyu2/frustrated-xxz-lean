module

public import XXZ.WallTriangle
public import XXZ.WallTransfer

/-!
# Lower bounds on every wall eigenvalue with a support constraint
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Solution (D : ι → Index ι) (h t : ℝ) (v : Coeff ι) : Prop where
  reg : Regular D
  pos : 0 < t
  large : 64*t ≤ h
  tame : Tame D v
  eqn : update D (t/h) v = v

variable {D : ι → Index ι} {h t a : ℝ} {v x : Coeff ι}

theorem exists_solution (hr : Regular D) (ht : 0 < t) (hh : 64*t ≤ h) :
    ∃ v, Solution D h t v := by
  obtain ⟨u,hu,he⟩ := solve hr (a := t/h) (by
    have hp : 0 < h := by linarith
    rw [abs_of_pos (by positivity),div_le_iff₀ hp]
    linarith)
  exact ⟨u,hr,ht,hh,hu,he⟩

theorem Solution.hh (hs : Solution D h t v) : 0 < h := by linarith [hs.pos,hs.large]

theorem Solution.vac (hs : Solution D h t v) :
    let y := (exp (field v)).row ∅
    y ∅ = 1 ∧ y ᵥ* wallH D h t = level h v • y := by
  constructor
  · rw [row_apply,exp_strict (field_strict _) _ _ le_rfl,Matrix.one_apply_eq]
  · funext F
    exact shifted_vacuum hs.hh hs.eqn F

theorem Solution.lower (hs : Solution D h t v) {z : ℂ}
    (hx : x ≠ 0) (ha : Above x a) (he : x ᵥ* wallH D h t = z • x) :
    (level h v).re + (h-32*t) * a ≤ z.re := by
  let y := x ᵥ* exp (-field v)
  have hy : y ≠ 0 := by
    intro hy
    have hy' := congrArg (fun w => w ᵥ* exp (field v)) hy
    simp only [y,vecMul_vecMul,show exp (-field v) * exp (field v) = 1 by
      simpa using cancel (-field v),vecMul_one,zero_vecMul] at hy'
    exact hx hy'
  have hr (b : ℝ) : y ᵥ* transfer D h t v b = (offset h v b - z) • y := by
    have hm : y ᵥ* shifted D h t v = z • y := by
      rw [shifted,changeBase,← vecMul_vecMul,← vecMul_vecMul]
      unfold y
      rw [vecMul_vecMul x,show exp (-field v) * exp (field v) = 1 by
        simpa using cancel (-field v),vecMul_one,he,smul_vecMul]
    rw [transfer,vecMul_sub,vecMul_smul,vecMul_one,hm,sub_smul]
  let b := h * Fintype.card ι
  have hb (F : Index ι) (hF : y F ≠ 0) :
      ∑ G, ‖transfer D h t v b F G‖ ≤ b - (h-32*t)*a :=
    (transfer_bound hs.reg hs.pos hs.hh hs.tame hs.eqn le_rfl F).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (ha.transformed v F hF)
        (by linarith [hs.large,hs.pos])) _)
  have hz := eig_bound hy (hr b) hb
  rw [offset,Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hz
  linarith

end XY.Square.Walls
