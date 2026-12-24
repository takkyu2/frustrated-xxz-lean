module

public import J1J2.CuspGap

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

open Pulse.Axis

variable {ω ξ : State} {g : ℝ}

theorem z_mid {u v w : State} (hw : TI w) (hu : TI u) (hv : TI v) (h : Mid w u v) :
    atom true w = (atom true u + atom true v)/2 := by
  rw [atom_z hw,atom_z hu,atom_z hv]
  refine tendsto_nhds_unique (bz_limit hw) ?_
  exact (((bz_limit hu).add (bz_limit hv)).div_const 2).congr fun i => (checker_mid _ h).symm

theorem z_phase {z : ℂ} (hz : ‖z‖ = 1) (v : State) :
    atom true (XY.phase z v) = atom true v := by
  have he (x y) : XY.phase z v [(x,true),(y,false)] = v [(x,true),(y,false)] :=
    phase_neutral hz _ _ (by simp [XY.charge])
  have hi (x y) : XY.phase z v [(x,true),(x,false),(y,true),(y,false)] =
      v [(x,true),(x,false),(y,true),(y,false)] := phase_neutral hz _ _ (by simp [XY.charge])
  have hc : checker (XY.phase z v) = checker v := by
    funext x
    simp only [checker,checkerCorr,joint,corr,he,hi]
  exact congrArg Gram.weight hc

theorem z_face (hg : 0 ≤ g) (hu : g < 1/2) :
    IsCompact {v | Minimizer (1/2) 1 g v ∧ atom true v = 0} := by
  let s := {v | Minimizer (1/2) 1 g v}
  have hc : IsCompact s := by
    simp only [s,Minimizer,Set.ofPred_and]
    exact Square.ti_compact.inter_right (closed_all fun _ => closed_all fun _ =>
      isClosed_le (density_continuous _ _ _) continuous_const)
  have hf : ContinuousOn (atom true) s := by
    intro v hv
    exact atom_continuity true (tendsto_id.mono_left nhdsWithin_le_nhds) hv.1
      (tendsto_const_nhds (x:=(1/2:ℝ))) (tendsto_const_nhds (x:=(1:ℝ)))
      (tendsto_const_nhds (x:=g)) hu (by norm_num [Instrument.weight])
      ((show ∀ᶠ i in 𝓝[s] v, i ∈ s from self_mem_nhdsWithin).mono fun i hi => ⟨by norm_num,by norm_num,hg,hi⟩)
  refine hc.of_isClosed_subset ?_ (fun _ h => h.1)
  apply IsSeqClosed.isClosed
  intro v ω hv hw
  have hv' : ∀ᶠ n in atTop, v n ∈ s := Eventually.of_forall fun n => (hv n).1
  have hm := hc.isClosed.mem_of_tendsto hw hv'
  have ht : Tendsto v atTop (𝓝[s] ω) := tendsto_nhdsWithin_iff.mpr ⟨hw,hv'⟩
  refine ⟨hm,tendsto_nhds_unique (Tendsto.comp (hf ω hm) ht) ?_⟩
  exact tendsto_const_nhds.congr fun i => (hv i).2.symm

/-- Requiring a zero staggered Z atom selects a compact face in hopping
coordinates. Extremality on this face gives ordinary translation ergodicity. -/
theorem z_extreme (hg : 0 ≤ g) (hu : g < 1/2) :
    ∃ v, Minimizer (1/2) 1 g v ∧ atom true v = 0 ∧ ErgodicTable plane v := by
  obtain ⟨u,h,he⟩ := ground_zero_z g
  obtain ⟨v,hv,_,hp⟩ := peak (z_face hg hu)
    (show twist u ∈ {v | Minimizer (1/2) 1 g v ∧ atom true v = 0} from
      ⟨h.twist_min,(z_twist _).trans he⟩)
    (f:=fun _ => 0) continuous_const (fun _ _ _ _ => by norm_num)
  refine ⟨v,hv.1,hv.2,hv.1.1,?_⟩
  intro a b ha hb hm
  change Mid v a b at hm
  have hm' : density (1/2) 1 g v = (density (1/2) 1 g a + density (1/2) 1 g b)/2 := by
    rw [← hm.eq]
    simp only [density,bondMean,pair,joint,Pi.add_apply,Pi.smul_apply,Complex.add_re,
      Complex.smul_re,smul_eq_mul,Fintype.sum_bool]
    ring
  have h1 := hv.1.2 a ha
  have h2 := hv.1.2 b hb
  have hz := z_mid hv.1.1 ha hb hm
  apply hp _ ⟨⟨ha,fun w hw => le_trans (by linarith only [hm',h2]) (hv.1.2 w hw)⟩,?_⟩
    _ ⟨⟨hb,fun w hw => le_trans (by linarith only [hm',h1]) (hv.1.2 w hw)⟩,?_⟩ hm
  all_goals linarith only [hz,hv.2,atom_nonneg true ha,atom_nonneg true hb]

theorem aligned (hg : 0 ≤ g) (hu : g < 1/2) :
    ∃ v, Ground (1/2) 1 g v ∧ bX v = 0 ∧ bZ v = 0 := by
  obtain ⟨u,h,he,her⟩ := z_extreme hg hu
  obtain ⟨z,hz,hr⟩ := phase_orthogonal (amplitude u)
  let v := XY.phase z u
  have hh : ErgodicTable plane v :=
    her.rotate (q:=fun _ => z) (fun _ => hz) (by intros; rfl)
  have hx : xcorr (twist v) = kernel false v := by
    funext x
    simp only [kernel,Bool.false_eq_true,ite_false,xcorr,transverseKernel,twist_pair,
      stagger_zero,Complex.ofReal_one,one_mul,Complex.add_re,Complex.re_ofReal_mul]
    rcases mul_self_eq_one_iff.mp (stagger_unit x) with hp|hp <;> rw [hp] <;> ring
  refine ⟨twist v,(h.phase hz).ground,?_,?_⟩
  · rw [bX,hx]
    change bx v = 0
    rw [bx_ergodic hh,show amplitude v = z*amplitude u from phase_amplitude _ _,hr]
    norm_num
  · exact (z_twist v).trans ((z_phase hz _).trans he)

end FrustratedXXZ
