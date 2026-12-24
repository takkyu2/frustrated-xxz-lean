module

public import XXZ.TurnTable

/-!
# Uniform control of local observables under the unitary trial
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


open Expansion Switch Matrix
variable {L : ℕ} {m : Table (Site L)} {t K : ℝ} {T : Generator} {ω : State}

def central (m : Table (Site L)) : Table (Site L) :=
  block L fun z => XY.pull (Equiv.addLeft z).toEmbedding m

theorem central_mem (h : m ∈ ensembles (Site L)) : central m ∈ ensembles (Site L) :=
  block_mem convex_closedConvexHull L _ fun _ => pull_ensemble h _

theorem central_uniform (m : Table (Site L)) : Uniform (central m) := by
  intro z
  funext w
  rw [pull_apply,central,block_apply,block_apply]
  refine Fintype.sum_equiv (Equiv.addRight z) _ _ (fun i => ?_)
  simp only [Equiv.coe_addRight,pull_apply,relabel_comp]
  congr 3
  funext x
  exact (add_assoc i z x).symm

theorem meanRead_eq (h : m ∈ ensembles (Site L)) :
    meanRead (traceMean m) = view (central m) := by
  have hr : Rep m := ensemble_family h
  funext w
  rw [meanRead,view,central,block_apply,block_apply]
  unfold block
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [readAt,traceMean,LinearMap.coe_mk,AddHom.coe_mk,atSite,hr.word,pull_apply,relabel_comp]
  rfl

theorem central_id (hu : Uniform m) : central m = m := by
  unfold Uniform at hu
  simp only [central,hu,block_const]

theorem motion_zero (hu : Uniform m) (hm : m ∈ ensembles (Site L)) (T : Generator) :
    motion m T 0 = view m := by
  have hr : Rep m := ensemble_family hm
  have he : basisChange m (adjointPath (T.box L) 0) = m := by
    funext w
    simp [adjointPath,basisChange,act,hr.word,NormedSpace.exp_zero]
  rw [motion,dualPath,he,meanRead_eq hm,central_id hu]

theorem motion_bound (hb : (T.box L)ᴴ = -T.box L) (hm : m ∈ ensembles (Site L)) (r : ℝ) :
    motion m T r ∈ bounded := by
  have hv := changed_ensemble hm (path_gate hb r)
  rw [motion,dualPath,meanRead_eq hv,mem_bounded]
  exact fun _ => ensemble_bound (central_mem hv) _

theorem motion_work (ht : 0 ≤ t) (hk : 0 ≤ K) (hL : Even (L+3))
    (hb : (T.box L)ᴴ = -T.box L) (hm : m ∈ ensembles (Site L)) (r : ℝ) :
    (1+r^2)*(pressure t K (2*K) - boxPressure t K (2*K) L - 6*t/((L:ℝ)+3)) ≤
      work t K r (motion m T r) := by
  have hv := changed_ensemble hm (path_gate hb r)
  rw [motion,dualPath,meanRead_eq hv]
  exact work_bound ht hk hL (central_uniform _) (central_mem hv) r

theorem motion_limit (T : Generator) (hb : ∀ L, (T.box L)ᴴ = -T.box L)
    (h : TI ω) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => motion (sampleBox ω (N n)) T (s n)) atTop (𝓝 ω) := by
  refine tendsto_pi_nhds.mpr fun w => ?_
  have hc : Continuous (fun v => T.action v w) := (continuous_apply _).comp T.action.continuous
  obtain ⟨C,hC⟩ := bounded_compact.exists_bound_of_continuousOn hc.continuousOn
  have he (L : ℕ) (r : ℝ) :
      ‖motion (sampleBox ω L) T r w - approx ω L w‖ ≤ C * ‖r‖ := by
    let m := sampleBox ω L
    have hm := sampleBox_mem h.1 L
    have hv (x : ℝ) : HasDerivAt (fun r => motion m T r w) (T.action (motion m T x) w) x :=
      motion_deriv T (hb L) m 0 w x
    have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => motion m T r w) (f' := fun x => T.action (motion m T x) w)
      (fun x _ => (hv x).hasDerivWithinAt)
      (fun x _ => hC _ (motion_bound (hb L) hm x)) (convex_univ (𝕜:=ℝ))
      (Set.mem_univ 0) (Set.mem_univ r)
    rw [motion_zero (uniform ω L) hm,sub_zero] at hd
    exact hd
  have hz := squeeze_zero_norm (fun n => he (N n) (s n)) (by
    simpa only [norm_zero,mul_zero] using hs.norm.const_mul C)
  have hx := tendsto_pi_nhds.mp ((approx_limit h).comp hN) w
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hz.add hx

end XY.Square.Dynamic
