module

public import J1J2.SurfaceBlocks

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace Surface

variable {L : ℕ} {t K g : ℝ} {ω : State} {ψ : Wave (Site L)}

open TorusWindow

def mean (L : ℕ) (ω : State) : State :=
  fun w => block L fun i => ω (relabel (liftSite L i + ·) w)

theorem mean_same (h : TI ω) (L : ℕ) : mean L ω = ω := by
  funext w
  simp only [mean,h.2,block_const]

theorem mean_local (h : Local ω) (L : ℕ) : Local (mean L ω) := by
  intro X _ f
  let t (i : Site L) := f.trans (Equiv.addLeft (liftSite L i)).toEmbedding
  have he : (fun w => mean L ω (relabel f w)) = block L (fun i => pull (t i) ω) := by
    funext w
    simp only [mean,block_apply,pull_apply,relabel_comp]
    rfl
  rw [he]
  exact block_mem convex_closedConvexHull _ _ fun i => h _ (t i)

theorem mean_ti (h : mass ψ = 1) : TI (mean L (weave ψ)) := by
  refine ⟨mean_local (weave_local h) _,fun x w => ?_⟩
  simp only [mean,block]
  apply Fintype.sum_equiv (Equiv.addRight (project L x))
  intro i
  rw [relabel_comp,Equiv.coe_addRight]
  have he : (liftSite L i + ·) ∘ (x + ·) = (liftSite L i + x + ·) :=
    funext fun _ => (add_assoc ..).symm
  rw [he,weave_shift ψ (x:=liftSite L i+x) (y:=liftSite L (i + project L x))
    (by rw [project_add,section_eq,section_eq])]

theorem approx_weave (h : mass ψ = 1) : approx (weave ψ) L = averaged L ψ := by
  funext w
  rw [approx,sampleBox,block_apply]
  simp only [pull_apply,weave_lift h]
  simp only [relabel_comp]
  change block L (fun i => pureMoments ψ (relabel (shiftMap L i) w)) = _
  rw [averaged_eq]
  simp [block,Complex.real_smul,mul_sum]

end Surface
end FrustratedXXZ
