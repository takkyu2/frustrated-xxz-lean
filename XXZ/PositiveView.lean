module

public import XXZ.CenterCircle
public import XXZ.Strict

/-!
# Positive representatives of translation-averaged occupation tables
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {L : ℕ} {m n : Table (Site L)} {ω η : State}
  {t K μ h E δ : ℝ} {S : Finset (Word Cell)} {ψ : Wave (Site L)}

theorem compact (X : Type) [Fintype X] : IsCompact (ensembles X) := by
  refine (family_compact X).of_isClosed_subset isClosed_closedConvexHull ?_
  intro m hm
  obtain ⟨v,hv⟩ := ensemble_family hm
  exact ⟨v,show family v [] = 1 by rw [← hv,ensemble_empty hm],hv.symm⟩

theorem read_root {m : Table X} (hm : m ∈ ensembles X) (w : Word X) :
    (m w).re ≤ (root (Diag.prob m) w).re := by
  have hr : Rep m := ensemble_family hm
  have hs : Rep (root (Diag.prob m)) := ensemble_family (root_mem (Switch.prob_law hm))
  rw [← hr.word,← hs.word]
  simp only [moment,Complex.re_sum]
  refine sum_le_sum fun σ _ => sum_le_sum fun τ _ => ?_
  rcases word_binary w σ τ with he|he
  · simp [he]
  rw [he,one_mul,one_mul]
  change (Diag.entry m σ τ).re ≤ (Diag.entry (root (Diag.prob m)) σ τ).re
  rw [root_entry,Complex.ofReal_re]
  exact (Complex.re_le_norm _).trans (entry_bound hr _ _)

theorem prob_fixed (hu : Uniform m) (hm : Rep m) (x : Site L) (σ) :
    Diag.prob m (σ ∘ Equiv.addLeft x) = Diag.prob m σ := by
  let e := Equiv.addLeft x
  have he := Diag.mean_pull hm e.toEmbedding (fun τ => if τ = σ ∘ e then 1 else 0)
  rw [show XY.pull e.toEmbedding m = m from hu x] at he
  have hi (τ : Config (Site L)) : τ ∘ e.toEmbedding = σ ∘ e ↔ τ = σ := by
    refine ⟨fun h => ?_,fun h => by rw [h]; rfl⟩
    exact funext (fun y => by obtain ⟨z,rfl⟩ := e.surjective y; exact congrFun h z)
  simp only [Diag.mean,hi,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true] at he
  exact he

theorem root_uniform (hu : Uniform m) (hm : Rep m) :
    UniformWave (Switch.rootWave (Diag.prob m)) := by
  intro x
  funext σ
  exact congrArg (fun a : ℝ => (Real.sqrt a : ℂ)) (prob_fixed hu hm _ _)

theorem uniform_table (hv : UniformWave ψ) : Uniform (pureMoments ψ) := by
  intro x
  funext w
  have hh := move_moment (Equiv.addLeft x) ψ w
  rw [show move (Equiv.addLeft x) ψ = ψ from hv x] at hh
  exact hh

def image (m : Table (Site L)) := view (central m)

theorem image_eq (hu : Uniform m) : image m = view m := by rw [image,central_id hu]

theorem image_word (m : Table (Site L)) (w : Word Cell) :
    image m w = block L fun i => m (relabel (shiftMap L i) w) := by
  simp only [image,view,central,block_apply,pull_apply,relabel_comp]
  rfl

theorem image_pure (ψ : Wave (Site L)) : image (pureMoments ψ) = averaged L ψ := by
  funext w
  rw [image_word]
  simp [averaged,block]

theorem image_mix (m n : Table (Site L)) (a b : ℝ) :
    image (a • m + b • n) = a • image m + b • image n := by
  funext w
  simp only [image_word,block,Pi.add_apply,Pi.smul_apply,smul_add,Finset.sum_add_distrib,
    Finset.smul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem image_cont (L) : Continuous (image (L := L)) := by
  apply continuous_pi
  intro w
  simp only [image_word,block]
  fun_prop

theorem root_mass {m : Table X} (hm : m ∈ ensembles X) : mass (Switch.rootWave (Diag.prob m)) = 1 := by
  have hp := Switch.prob_law hm
  simp [mass,Switch.rootWave,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hp.nonneg _),hp.mass]

end XY.Square.Selection
