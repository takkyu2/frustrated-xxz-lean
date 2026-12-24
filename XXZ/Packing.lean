module

public import XXZ.Instrument

/-!
# Positive-density packings and removal of the periodic seam
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Matrix Switch

variable {L : ℕ} {X : Type} [Fintype X] {ω : State} {t K μ : ℝ}

def tr (g : X ↪ Site L) (i : Site L) := g.trans (Equiv.addLeft i).toEmbedding

def Separated (g : X ↪ Site L) (s : Finset (Site L)) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y, tr g i x ≠ tr g j y

theorem packing [Nonempty X] (g : X ↪ Site L) :
    ∃ s : Finset (Site L), Separated g s ∧
      volume L ≤ (s.card:ℝ) * (Fintype.card X : ℝ)^2 := by
  let T := Finset.univ.filter (Separated g)
  have he : ∅ ∈ T := by simp [T,Separated]
  obtain ⟨s,hs,hm⟩ := Finset.exists_max_image T Finset.card ⟨_,he⟩
  have h := (Finset.mem_filter.mp hs).2
  refine ⟨s,h,?_⟩
  let f (p : s × X × X) := p.1.val + g p.2.1 - g p.2.2
  have hf : Function.Surjective f := by
    intro i
    by_cases hi : i ∈ s
    · let x := Classical.arbitrary X
      exact ⟨(⟨i,hi⟩,x,x),add_sub_cancel_right _ _⟩
    have hb : ¬ Separated g (insert i s) := by
      intro hh
      have hl := hm (insert i s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
      rw [Finset.card_insert_of_notMem hi] at hl
      omega
    unfold Separated at hb
    push Not at hb
    obtain ⟨j,hj,k,hk,hn,x,y,hu⟩ := hb
    change j + g x = k + g y at hu
    rcases Finset.mem_insert.mp hj with rfl|hj <;> rcases Finset.mem_insert.mp hk with hv|hk
    · exact False.elim (hn hv.symm)
    · exact ⟨(⟨k,hk⟩,y,x),sub_eq_iff_eq_add.mpr hu.symm⟩
    · subst k
      exact ⟨(⟨j,hj⟩,x,y),sub_eq_iff_eq_add.mpr hu⟩
    · exact False.elim (h _ hj _ hk hn _ _ hu)
  have hn := Fintype.card_le_of_surjective _ hf
  simp only [Fintype.card_prod,Fintype.card_coe] at hn
  unfold volume Site
  rw [Fintype.card_prod]
  rw [sq]
  exact_mod_cast hn

def surplus (t K μ : ℝ) (L : ℕ) : Op (Site L) :=
  hamiltonian t K μ L + ((boxPressure t K μ L * volume L:ℝ):ℂ) • 1

theorem surplus_lower (t K μ : ℝ) (L : ℕ) : Lower (surplus t K μ L) := by
  apply Lower.normalize
  intro ψ hm
  rw [surplus,ev_add,ev_smul,ev_one,hm,Complex.add_re,Complex.re_ofReal_mul,Complex.ofReal_re]
  have h := box_min_energy t K μ hm
  unfold energy at h
  linarith

theorem moment_h (t K μ : ℝ) {m : Table (Site L)} (hm : Rep m) :
    (moment m (hamiltonian t K μ L)).re = total t K μ L m := by
  obtain ⟨ψ,rfl⟩ := hm
  rw [moment_family,Complex.re_sum]
  change ∑ i, energy t K μ L (ψ i) = _
  simp only [← total_pure,total,XY.total,countPairs,joint,pair,family_apply,pureMoments,
    Complex.re_sum,Finset.mul_sum,Finset.sum_sub_distrib]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· - ·)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · exact Finset.sum_comm
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem surplus_eq (t K μ : ℝ) (L : ℕ) (h : Local ω) :
    (moment (sampleBox ω L) (surplus t K μ L)).re = volume L * excess t K μ ω L := by
  have hm := sampleBox_mem h L
  have hr : Rep (sampleBox ω L) := ensemble_family hm
  have he : moment (sampleBox ω L) 1 = 1 := by
    rw [← wordOp_nil,hr.word,ensemble_empty hm]
  rw [surplus,moment_add,Complex.add_re,moment_h t K μ hr,moment_smul,he,
    mul_one,Complex.ofReal_re,sample_total,excess]
  ring

def readout (ω : State) (f : X ↪ Cell) (A : Op X) := (moment (pull f ω) A).re

theorem readout_continuous (f : X ↪ Cell) (A : Op X) :
    Continuous (fun ω => readout ω f A) := by
  simp only [readout,moment,pull_apply]
  fun_prop

theorem translate (h : Local ω) (f : X ↪ Cell) (A : Op X)
    (hi : Function.Injective (project L ∘ f)) (z : Site L) :
    (moment (sampleBox ω L) (extendOp (tr (reduction L f hi) z) A)).re =
      readout (approx ω L) f A := by
  have hr : Rep (sampleBox ω L) := ensemble_family (sampleBox_mem h _)
  rw [hr.embedded,readout]
  congr 2
  funext w
  rw [pull_apply,approx,relabel_comp]
  change sampleBox ω L (relabel ((z + ·) ∘ (project L ∘ f)) w) = _
  rw [← relabel_comp,(uniform ω L).shift]

theorem packed_limit [Nonempty X] (h : Minimizes t K μ ω) (f : X ↪ Cell) (A : Op X)
    (hp : ∀ L, Even (L+3) → ∀ hi : Function.Injective (project L ∘ f),
      ∀ s, Separated (reduction L f hi) s →
      Lower (surplus t K μ L + ∑ z ∈ s, extendOp (tr (reduction L f hi) z) A)) :
    0 ≤ readout ω f A := by
  have hu : Tendsto (fun i : ℕ => 2*i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => by show i ≤ 2*i+1; omega) tendsto_id
  have hlim := ((readout_continuous f A).continuousAt.tendsto.comp
    (approx_limit h.1)).add ((excess_zero h).const_mul ((Fintype.card X:ℝ)^2))
  rw [mul_zero,add_zero] at hlim
  apply ge_of_tendsto (hlim.comp hu)
  filter_upwards [hu.eventually (project_eventually_injective f)] with i hi
  let N := 2*i+1
  change Function.Injective (project N ∘ f) at hi
  obtain ⟨s,hs,hc⟩ := packing (reduction N f hi)
  have hn := (hp N ⟨i+2,by unfold N; omega⟩ hi s hs).sample (sampleBox_mem h.1.1 N)
  rw [moment_add,Complex.add_re,surplus_eq _ _ _ _ h.1.1,moment_sum,Complex.re_sum] at hn
  simp only [translate h.1.1 f A hi,Finset.sum_const,nsmul_eq_mul] at hn
  have hv := volume_pos N
  have he := (surplus_lower t K μ N).sample (sampleBox_mem h.1.1 N)
  rw [surplus_eq _ _ _ _ h.1.1] at he
  have h0 := nonneg_of_mul_nonneg_right he hv
  have hcard := pos_of_mul_pos_left (hv.trans_le hc) (sq_nonneg _)
  apply nonneg_of_mul_nonneg_right _ hcard
  change 0 ≤ (s.card:ℝ)*(readout (approx ω N) f A + (Fintype.card X : ℝ)^2*excess t K μ ω N)
  linarith [mul_le_mul_of_nonneg_right hc h0]

end XY.Square.Instrument
