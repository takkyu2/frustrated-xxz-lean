module

public import XXZ.Coupling

/-!
# From packed swaps to a uniform comparison for every individual bond
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Switch

variable {X : Type} [Fintype X] [DecidableEq X] {L : ℕ} {t K μ ε : ℝ}
  {p q : Config X → ℝ} {a : Bool} {s : Finset (Site L)} {m : Table (Site L)}

theorem batch (hp : ProbLaw p) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 < t) (K μ : ℝ) (e : Site L → (Bool ↪ X))
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Apart (e x) (e y)) :
    ∃ q : Config X → ℝ, ProbLaw q ∧
    (∀ f, score t K μ p f -
      3 * scale t K μ * ε * (∑ x ∈ s, contact (e x) f) ≤ score t K μ q f) ∧
    (∀ x ∈ s, score t K μ (blend ε p (e x)) (e x) ≤ score t K μ q (e x)) ∧
    (∀ f, (∀ x ∈ s, Apart (e x) f) →
      score t K μ (blend ε p f) f ≤ score t K μ (blend ε q f) f) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨p,hp,by simp,by simp,by simp⟩
  | @insert z s hz ih =>
    have hd (x) (hx : x ∈ s) : Apart (e z) (e x) :=
      hs _ (Finset.mem_insert_self z s) _ (Finset.mem_insert_of_mem hx) (by rintro rfl; contradiction)
    obtain ⟨q,hq,hl,hg,hk⟩ := ih fun x hx y hy => hs x (Finset.mem_insert_of_mem hx)
      y (Finset.mem_insert_of_mem hy)
    refine ⟨blend ε q (e z),hq.blend hε _,?_,?_,?_⟩
    · intro f
      rw [Finset.sum_insert hz,mul_add,add_comm (_ * contact _ _),← sub_sub]
      exact (sub_le_sub (hl f) le_rfl).trans (contact_loss hq hε ht K μ _ _)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hk _ fun i hi => (hd i hi).symm
      · exact (hg x hx).trans (apart_mono (hd x hx) hq hε ht K μ)
    · intro f hf
      have hz' := hf z (Finset.mem_insert_self _ _)
      rw [blend_comm hz']
      exact (hk f fun i hi => hf i (Finset.mem_insert_of_mem hi)).trans
        (apart_mono hz' (hq.blend hε _) hε ht K μ)

def permute (e : Equiv.Perm X) : Equiv.Perm (Config X) :=
  e.symm.arrowCongr (Equiv.refl Bool)

omit [DecidableEq X] in
theorem permute_prob {n : Table X} (hn : Rep n) (e : Equiv.Perm X) (he : pull e.toEmbedding n = n)
    (σ) : Diag.prob n (permute e σ) = Diag.prob n σ := by
  have ht := Diag.mean_pull hn e.toEmbedding (fun τ => if τ = permute e σ then 1 else 0)
  rw [he,Diag.mean,Diag.mean] at ht
  change (∑ τ, Diag.prob n τ * (if τ = permute e σ then 1 else 0)) =
    ∑ τ, Diag.prob n τ * (if permute e τ = permute e σ then 1 else 0) at ht
  simpa [(permute e).injective.eq_iff] using ht

theorem score_permute (t K μ : ℝ) (e : Equiv.Perm X) (he : ∀ σ, p (permute e σ) = q σ)
    (f : Bool ↪ X) :
    score t K μ p f = score t K μ q (f.trans e.toEmbedding) := by
  have hc (σ) : swap f (permute e σ) = permute e (swap (f.trans e.toEmbedding) σ) := conjugate e f σ
  have hd : dist p f = dist q (f.trans e.toEmbedding) := by
    symm
    refine Fintype.sum_equiv (permute e) _ _ fun σ => ?_
    simp only [travel,affinityAt,hc,he]
  rw [score,score,hd]
  congr 1
  symm
  refine Fintype.sum_equiv (permute e) _ _ fun σ => ?_
  rw [he]
  rfl

theorem gain_shift (hu : Uniform m) (hm : Rep m) (t K μ ε : ℝ) (x y : Site L) (a : Bool) :
    score t K μ (blend ε (Diag.prob m) (edge L x a)) (edge L x a) - amount t K μ m (edge L x a) =
    score t K μ (blend ε (Diag.prob m) (edge L y a)) (edge L y a) - amount t K μ m (edge L y a) := by
  let e := Equiv.addLeft (y-x)
  have hs : (edge L x a).trans e.toEmbedding = edge L y a := by
    rw [edge_translate,sub_add_cancel]
  have hp := permute_prob hm e (hu (y-x))
  have he (σ) : blend ε (Diag.prob m) (edge L x a) (permute e σ) =
      blend ε (Diag.prob m) (edge L y a) σ := by
    have hh : swap (edge L x a) (permute e σ) =
        permute e (swap ((edge L x a).trans e.toEmbedding) σ) := conjugate ..
    simp only [blend,hh,hs,hp]
  rw [score_permute t K μ e he,hs]
  have ht (z) : pair m z z = pair m 0 0 := by simpa using hu.pair z 0
  simp only [amount,edge,pairEmb,Function.Embedding.coeFn_mk,ite_true,Bool.false_eq_true,ite_false,
    hu.pair,hu.joint,ht]

def taxes (ε : ℝ) (a : Bool) (s : Finset (Site L)) (z : Site L) (b : Bool) :=
  ε * ∑ x ∈ s, contact (edge L x a) (edge L z b)

def gains (c : ℝ) (a : Bool) (s : Finset (Site L)) (z : Site L) (b : Bool) :=
  if z ∈ s ∧ b = a then c else 0

theorem taxes_sum (ε : ℝ) (a : Bool) (s : Finset (Site L)) :
    ∑ z, ∑ b, taxes ε a s z b = 8 * s.card * ε := by
  have he (b : Bool) : (∑ z, ∑ x ∈ s, contact (edge L x a) (edge L z b)) = s.card * (4:ℝ) := by
    rw [Finset.sum_comm]
    simp [contact_sum]
  simp only [taxes,Fintype.sum_bool,Finset.sum_add_distrib,← Finset.mul_sum,he]
  ring

theorem gains_sum (c : ℝ) (a : Bool) (s : Finset (Site L)) :
    ∑ z, ∑ b, gains c a s z b = s.card * c := by
  have he (z : Site L) : ∑ b, gains c a s z b = if z ∈ s then c else 0 := by
    by_cases hz : z ∈ s
    · simp [gains,hz]
    · simp [gains,hz]
  simp only [he]
  rw [← Finset.sum_filter]
  simp

theorem gain_bound {ω : State} (h : TI ω) (ht : 0 < t) (K μ : ℝ)
    (hε : ε ∈ Set.Icc (0:ℝ) 1) (y : Site L) (a : Bool) :
    score t K μ (blend ε (Diag.prob (sampleBox ω L)) (edge L y a)) (edge L y a) -
      amount t K μ (sampleBox ω L) (edge L y a) ≤
    4 * excess t K μ ω L + 24 * scale t K μ * ε := by
  obtain ⟨s,hs,hv⟩ := packing L a
  let n := sampleBox ω L
  let p := Diag.prob n
  let c := score t K μ (blend ε p (edge L y a)) (edge L y a) - amount t K μ n (edge L y a)
  let d := 3 * scale t K μ * ε
  have hm : n ∈ ensembles (Site L) := sampleBox_mem h.1 L
  have hr := ensemble_family hm
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg (by norm_num) (scale_nonneg ..)) hε.1
  obtain ⟨q,hq,hl,hg,_⟩ := batch (prob_law hm) hε ht K μ (fun x => edge L x a) (s := s) hs
  have hf (z : Site L) (b) : gains c a s z b - taxes d a s z b ≤
      amount t K μ (root q) (edge L z b) - amount t K μ n (edge L z b) := by
    rw [← score_root hq]
    by_cases he : z ∈ s ∧ b = a
    · rw [gains,ite_eq_left he,he.2]
      have hn : 0 ≤ taxes d a s z a := mul_nonneg hd
        (Finset.sum_nonneg fun _ _ => contact_nonneg ..)
      refine (sub_le_self _ hn).trans ?_
      unfold c p
      rw [gain_shift (uniform ω L) hr t K μ ε y z a]
      exact sub_le_sub (hg z he.1) le_rfl
    rw [gains,ite_eq_right he,taxes]
    unfold d
    linarith only [hl (edge L z b),amount_le hr ht K μ (edge L z b)]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ => hf z b
  simp only [Finset.sum_sub_distrib,gains_sum,taxes_sum,amount_sum] at hh
  have hu := allowance t K μ ω (root_mem hq)
  have hn : 0 ≤ excess t K μ ω L := by
    have he := allowance t K μ ω hm
    rw [sub_self] at he
    exact nonneg_of_mul_nonneg_right he (volume_pos L)
  have hs' : 0 < (s.card : ℝ) := by linarith only [hv,volume_pos L]
  apply le_of_mul_le_mul_left _ hs'
  change s.card * c ≤ _
  change total _ _ _ L n - _ ≤ _ at hu
  unfold d at hh
  linarith only [hh,hu,mul_le_mul_of_nonneg_right hv hn]

end Switch

end XY.Square
