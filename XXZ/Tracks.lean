module

public import XXZ.Lamp
public import XXZ.MotionLimit

/-!
# Translation averages of arbitrary full-space trial ensembles
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open XY.Square.Dynamic Switch Expansion

variable {t K μ a b c : ℝ} {v : Trial Run} {w : Observer} {ω : State}

def Trial.sample (v : Trial Run) (i : Run) := meanRead (traceMean (v.m i))

def Tracks (w : Observer) (ω : State) :=
  ∀ (z : ℂ) (u : Word Cell), w (z • flat u) = (z * ω u).re

theorem flat_all (u : Word Cell) : LocalSum (flat u) := by
  by_cases hu : 0 < u.length
  · exact flat_local u hu
  have h : u = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hu)
  have h₁ : flat [] = flat [(0,false),(0,true)] + flat [(0,true),(0,false)] := by
    funext L
    simp only [flat_eq,Pi.add_apply,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simpa only [atSite,relabel_cons,relabel_nil,wordOp_cons,wordOp_nil,mul_one,hop] using
      (anti_commute (shiftMap L x 0)).symm
  rw [h,h₁]
  exact (flat_local _ (by simp)).add (flat_local _ (by simp))

theorem sample_ti (hn : v.L = Prod.snd) (h : Tendsto v.sample stages (𝓝 ω)) : TI ω := by
  have he (i : Run) : v.sample i = view (central (v.m i)) := meanRead_eq (v.unit i)
  have hL : Tendsto v.L stages atTop := hn.symm ▸ stage_snd
  refine ⟨limit_local h ?_,limit_invariant h (Eventually.of_forall fun i => ?_)⟩
  · intro X _ f
    filter_upwards [hL.eventually (project_eventually_injective f)] with i hi
    simp only [he,view,relabel_comp]
    exact pull_ensemble (central_mem (v.unit i)) ⟨_,hi⟩
  rw [he]
  intro x u
  rw [view,relabel_comp]
  have hh := (central_uniform (v.m i)).shift (project (v.L i) x) (relabel (project (v.L i)) u)
  rw [relabel_comp] at hh
  simpa only [view,Function.comp_def,project_add] using hh

theorem take_sample (v : Trial Run) (hn : v.L = Prod.snd) :
    ∃ ω, TI ω ∧ Tendsto v.sample stages (𝓝 ω) := by
  obtain ⟨ω,_,h⟩ := stage_compact bounded_compact (u := v.sample)
    (Eventually.of_forall (fun i => by
      rw [Trial.sample,meanRead_eq (v.unit i),mem_bounded]
      exact fun _ => ensemble_bound (central_mem (v.unit i)) _))
  exact ⟨ω,sample_ti hn h,h⟩

theorem read_flat (v : Trial Run) (i : Run) (z : ℂ) (u : Word Cell) :
    v.read (z • flat u) i = (z * v.sample i u).re := by
  rw [Trial.read,mean,Pi.smul_apply,flat_eq,moment_smul,Trial.sample,meanRead,block_apply]
  simp only [block,readAt,traceMean,LinearMap.coe_mk,AddHom.coe_mk,Complex.real_smul,
    ← mul_sum,← moment_sum]
  rw [mul_left_comm,Complex.re_ofReal_mul,div_eq_inv_mul]

theorem tracks_of (h : Watches v stages w) (hh : Tendsto v.sample stages (𝓝 ω)) :
    Tracks w ω := by
  intro z u
  exact tendsto_nhds_unique_of_eventuallyEq (h _ ((flat_all u).scale z))
    (Complex.continuous_re.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hh u).const_mul z)) (Eventually.of_forall fun _ => read_flat _ _ _ _)

end XY.Square.Pulse
