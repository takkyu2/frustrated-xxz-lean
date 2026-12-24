module

public import J1J2.Model

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

variable {L : ℕ} {t K g : ℝ} {ω : State} {ψ : Wave (Site L)}

theorem average_layer (hm : mass ψ = 1) (v : Bool → Cell) (t K : ℝ) :
    (ev ψ (layerH L v t K)).re =
      volume L * ∑ a, bondMean t K (averaged L ψ) (v a) := by
  rw [layerH,ev_sum,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hs : (∑ x, pair (pureMoments ψ) (x + project L (v a)) (x + project L (v a))) =
      ∑ x, pair (pureMoments ψ) x x :=
    Equiv.sum_comp (Equiv.addRight _) (fun x => pair (pureMoments ψ) x x)
  simp only [ev_sum,Complex.re_sum,edgeH_ev,Mirror.bare,Mirror.pair_eq hm,
    ← pair_pure,bondMean,pair_averaged,joint_averaged,project_zero,add_zero,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hs,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hh := volume_pos L
  unfold volume at hh ⊢
  field_simp
  ring

theorem average_energy (hm : mass ψ = 1) (t K g : ℝ) :
    density t K g (averaged L ψ) = finiteEnergy t K g ψ / volume L := by
  rw [← boxH_ev,boxH,ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul,
    average_layer hm,average_layer hm,density,eq_div_iff (volume_pos _).ne']
  ring

theorem local_edge {X : Type} [Fintype X] {m : Table X} (h : m ∈ ensembles X)
    (t K : ℝ) (x y : X) :
    (moment m (edgeH t K x y)).re =
      -2*t*pair m x y + K*(joint m x y - (pair m x x + pair m y y)/2 + 1/4) := by
  have hr : Rep m := ensemble_family h
  have he : moment m 1 = 1 := by rw [← wordOp_nil,hr.word,ensemble_empty h]
  have ha := hr.adj (hop x y)
  rw [hop_adj] at ha
  have hj : (moment m (hop x x * hop y y)).re = joint m x y := by
    rw [← joint_word,hr.word]; rfl
  have hp (i j) : (moment m (hop i j)).re = pair m i j := by
    rw [← hop_word,hr.word]; rfl
  simp only [edgeH,piece,moment_add,moment_sub,moment_smul,ha,he,← Complex.ofReal_neg,
    ← Complex.ofReal_div,← Complex.ofReal_ofNat,
    Complex.re_ofReal_mul,Complex.add_re,Complex.sub_re,Complex.conj_re,
    Complex.one_re,hj,hp]
  ring

theorem sample_energy (h : Local ω) (t K g : ℝ) (L : ℕ) :
    (moment (sampleBox ω L) (boxH L t K g)).re = volume L * density t K g (approx ω L) := by
  have hs := uniform ω L
  have hh (x) : pair (sampleBox ω L) x x = pair (sampleBox ω L) 0 0 := by
    simpa using hs.pair x 0
  have hv (v : Bool → Cell) (s : ℝ) :
      (moment (sampleBox ω L) (layerH L v s K)).re =
        volume L * ∑ a, bondMean s K (approx ω L) (v a) := by
    simp only [layerH,moment_sum,Complex.re_sum,local_edge (sampleBox_mem h L),
      hs.pair,hs.joint,hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum]
    simp only [volume,bondMean,approx,pair,joint,relabel_cons,relabel_nil,project_zero]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [boxH,moment_add,moment_smul,Complex.add_re,Complex.re_ofReal_mul,hv,hv,density]
  ring

def residual (t K g : ℝ) (L : ℕ) :=
  boxH L t K g - ((boxMin t K g L * volume L:ℝ):ℂ) • (1 : Op (Site L))

theorem residual_lower (t K g : ℝ) (L : ℕ) : Lower (residual t K g L) := by
  apply Lower.normalize
  intro φ hm
  rw [residual,ev_sub,ev_smul,ev_one,hm,Complex.ofReal_one,mul_one,Complex.sub_re,boxH_ev,Complex.ofReal_re]
  exact sub_nonneg.mpr (box_lower hm t K g)

def gap (t K g : ℝ) (ω : State) (L : ℕ) :=
  density t K g (approx ω L) - boxMin t K g L

theorem residual_mean (h : Local ω) (t K g : ℝ) (L : ℕ) :
    (moment (sampleBox ω L) (residual t K g L)).re = volume L * gap t K g ω L := by
  have hm := sampleBox_mem h L
  have hr : Rep _ := ensemble_family hm
  have he : moment (sampleBox ω L) 1 = 1 := by rw [← wordOp_nil,hr.word,ensemble_empty hm]
  rw [residual,moment_sub,moment_smul,he,mul_one,Complex.sub_re,Complex.ofReal_re,
    sample_energy h,gap]
  ring

theorem box_comparison (h : Local ω) (t K g : ℝ) (L : ℕ) :
    boxMin t K g L ≤ density t K g (approx ω L) := by
  have he := (residual_lower t K g L).sample (sampleBox_mem h L)
  rw [residual_mean h] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (volume_pos L))

theorem BoxGround.average (h : BoxGround t K g ψ) :
    density t K g (averaged L ψ) = boxMin t K g L := (average_energy h.1 ..).trans h.value.symm

theorem averaged_minimizer {N : ℕ → ℕ} {φ : ∀ n, Wave (Site (N n))}
    (hN : Tendsto N atTop atTop) (hφ : ∀ n, BoxGround t K g (φ n))
    (hw : Tendsto (fun n => averaged (N n) (φ n)) atTop (𝓝 ω)) :
    Minimizer t K g ω := by
  refine ⟨averaged_limit hN (fun n => (hφ n).1) hw,?_⟩
  intro v hv
  have he := (density_continuous t K g).continuousAt.tendsto.comp hw
  have hf := (density_continuous t K g).continuousAt.tendsto.comp ((approx_limit hv).comp hN)
  exact le_of_tendsto_of_tendsto he hf (Eventually.of_forall fun n =>
    (hφ n).average.le.trans (box_comparison hv.1 _ _ _ _))

theorem thermodynamic (t K g : ℝ) :
    Tendsto (boxMin t K g) atTop (𝓝 (bulkEnergy t K g)) := by
  choose φ hφ using ground_exists t K g
  apply tendsto_of_subseq_tendsto
  intro N hN
  obtain ⟨v,_,u,hu,hv⟩ := bounded_compact.tendsto_subseq
    (x := fun n => averaged (N n) (φ (N n))) (fun n => averaged_bound (hφ _).1)
  have hm := averaged_minimizer (φ := fun n => φ (N (u n))) (hN.comp hu.tendsto_atTop)
    (fun n => hφ _) hv
  refine ⟨u,?_⟩
  have he := (density_continuous t K g).continuousAt.tendsto.comp hv
  simpa only [Function.comp_def,fun i => (hφ i).average,hm.value] using he

theorem gap_zero (h : Minimizer t K g ω) : Tendsto (gap t K g ω) atTop (𝓝 0) := by
  have he := (density_continuous t K g).continuousAt.tendsto.comp (approx_limit h.1)
  unfold gap
  simpa only [Function.comp_def,h.value,sub_self] using he.sub (thermodynamic t K g)

variable {X : Type} [Fintype X]

theorem packed_limit [Nonempty X] (h : Minimizer t K g ω) (f : X ↪ Cell) (A : Op X)
    (hp : ∀ L, Even (L+3) → ∀ hi : Function.Injective (project L ∘ f),
      ∀ s, Separated (reduction L f hi) s →
      Lower (residual t K g L + ∑ z ∈ s, extendOp (tr (reduction L f hi) z) A)) :
    0 ≤ readout ω f A := by
  have hu : Tendsto (fun i : ℕ => 2*i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => by show i ≤ 2*i+1; omega) tendsto_id
  have hlim := ((readout_continuous f A).continuousAt.tendsto.comp
    (approx_limit h.1)).add ((gap_zero h).const_mul ((Fintype.card X:ℝ)^2))
  rw [mul_zero,add_zero] at hlim
  apply ge_of_tendsto (hlim.comp hu)
  filter_upwards [hu.eventually (project_eventually_injective f)] with i hi
  let N := 2*i+1
  change Function.Injective (project N ∘ f) at hi
  obtain ⟨s,hs,hc⟩ := packing (reduction N f hi)
  have hn := (hp N ⟨i+2,by unfold N; omega⟩ hi s hs).sample (sampleBox_mem h.1.1 N)
  rw [moment_add,Complex.add_re,residual_mean h.1.1,moment_sum,Complex.re_sum] at hn
  simp only [translate h.1.1 f A hi,Finset.sum_const,nsmul_eq_mul] at hn
  have hv := volume_pos N
  have he := (residual_lower t K g N).sample (sampleBox_mem h.1.1 N)
  rw [residual_mean h.1.1] at he
  have h0 := nonneg_of_mul_nonneg_right he hv
  have hcard := pos_of_mul_pos_left (hv.trans_le hc) (sq_nonneg _)
  apply nonneg_of_mul_nonneg_right _ hcard
  change 0 ≤ (s.card:ℝ)*(readout (approx ω N) f A + (Fintype.card X : ℝ)^2*gap t K g ω N)
  linarith [mul_le_mul_of_nonneg_right hc h0]

end FrustratedXXZ
