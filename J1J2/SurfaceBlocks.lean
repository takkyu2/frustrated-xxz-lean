module

public import J1J2.SpinSweep
public import XXZ.Replicate

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace Surface

variable {L : ℕ} {t K g : ℝ} {ω : State} {ψ : Wave (Site L)}

/-- Bijective decomposition of ℤ² into (L + 3) × (L + 3) tile blocks, labeling each tile by its lower-left corner. -/
def addr (L : ℕ) : Cell ↪ Cell × Site L where
  toFun x := (x - liftSite L (project L x), project L x)
  inj' := by
    intro x y he
    change (x - liftSite L (project L x), project L x) =
      (y - liftSite L (project L y), project L y) at he
    have hp : project L x = project L y := congrArg Prod.snd he
    have hq := congrArg Prod.fst he
    simp only [hp,sub_left_inj] at hq
    exact hq

def weave (ψ : Wave (Site L)) : State := pull (addr L) (Blocks.copies ψ)

theorem weave_local (hm : mass ψ = 1) : Local (weave ψ) := by
  intro X _ f
  change pull f (pull (addr L) (Blocks.copies ψ)) ∈ ensembles X
  rw [pull_comp]
  exact Blocks.valid hm _ _

theorem weave_shift (ψ : Wave (Site L)) {x y : Cell} (hp : project L x = project L y)
    (w : Word Cell) : weave ψ (relabel (x + ·) w) = weave ψ (relabel (y + ·) w) := by
  let e := Equiv.addLeft (x-y)
  have he : (addr L) ∘ (x + ·) =
      (fun p : Cell × Site L => (e p.1,p.2)) ∘ (addr L) ∘ (y + ·) := by
    funext i
    simp only [addr,Function.Embedding.coeFn_mk,Function.comp_apply,project_add,hp,e,
      Equiv.coe_addLeft]
    congr 1
    abel
  simp only [weave,pull_apply,relabel_comp]
  rw [he,← relabel_comp,Blocks.relabel_index]

theorem weave_lift (hm : mass ψ = 1) (w : Word (Site L)) :
    weave ψ (relabel (liftSite L) w) = pureMoments ψ w := by
  let f : Site L → Cell × Site L := fun y => (0,y)
  have he : (addr L) ∘ (liftSite L) = f := by
    funext i
    simp only [Function.comp_apply,addr,Function.Embedding.coeFn_mk,TorusWindow.section_eq,sub_self,f]
  have hs (v : Word (Site L)) : Blocks.select 0 (relabel f v) = v := by
    simp [Blocks.select,relabel,f]
  rw [weave,pull_apply,relabel_comp,he,Blocks.copies]
  cases w with
  | nil => simp [Blocks.used,relabel,pureMoments,ev_one,hm]
  | cons z v =>
    have hu : Blocks.used (relabel f (z::v)) = {0} := by
      ext b
      simp [Blocks.used,relabel,f]
      exact fun _ _ _ h => h.symm
    rw [hu,prod_singleton,hs]

end Surface
end FrustratedXXZ
