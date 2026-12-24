module

public import XXZ.WordBudget

/-!
# Bounding the overlap of two ranges without a volume factor
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X ι κ : Type} [Fintype ι] [Fintype κ]
variable {w : ι → Word X} {u : κ → Word X} {c : ι → ℂ} {f : κ → ℂ}
variable {a b : ℝ} {d e : ℕ}

def shared (v p : Word X) (c f : ℂ) :=
  if Disjoint (sites v) (sites p) then 0 else c*f

def touch (x : X) (v p : Word X) (c f : ℂ) := cost v c x * (∑ y ∈ sites v, cost p f y)

theorem shared_le (x : X) (v p : Word X) (c f : ℂ) :
    cost (v++p) (shared v p c f) x ≤ touch x v p c f + touch x p v f c := by
  have hn (v p : Word X) (c f : ℂ) : 0 ≤ touch x v p c f :=
    mul_nonneg (cost_nn _ _ _) (sum_nonneg fun _ _ => cost_nn _ _ _)
  by_cases hd : Disjoint (sites v) (sites p)
  · simpa [cost,shared,hd] using add_nonneg (hn v p c f) (hn p v f c)
  obtain ⟨y,hy,hz⟩ := not_disjoint_iff.mp hd
  have hl (v p : Word X) (c f : ℂ) (hx : x ∈ sites v) (hy : y ∈ sites v) (hz : y ∈ sites p) :
      ‖c‖ * ‖f‖ ≤ touch x v p c f := by
    rw [touch,cost,ite_eq_left hx]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hh := single_le_sum (f := cost p f) (fun _ _ => cost_nn _ _ _) hy
    simpa only [cost,ite_eq_left hz] using hh
  simp only [cost,sites_append,mem_union,shared,ite_eq_right hd,norm_mul]
  split
  · rename_i h
    rcases h with hx|hx
    · exact (hl v p c f hx hy hz).trans (le_add_of_nonneg_right (hn p v f c))
    rw [mul_comm]
    exact (hl p v f c hx hz hy).trans (le_add_of_nonneg_left (hn v p c f))
  exact add_nonneg (hn v p c f) (hn p v f c)

theorem touch_sum (hw : ∀ i, 0 < (w i).length ∧ (w i).length ≤ d)
    (hc : ∀ x, ∑ i, cost (w i) (c i) x ≤ a) (hb : 0 ≤ b)
    (hf : ∀ x, ∑ j, cost (u j) (f j) x ≤ b) (x : X) :
    ∑ i, ∑ j, touch x (w i) (u j) (c i) (f j) ≤ d*a*b := by
  calc
    _ ≤ ∑ i, cost (w i) (c i) x * ((d:ℝ)*b) := by
      refine sum_le_sum fun i _ => ?_
      unfold touch
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ (cost_nn _ _ _)
      apply (sum_le_sum (fun y _ => hf y)).trans
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hb
      exact_mod_cast (((w i).map Prod.fst).toFinset_card_le.trans (by simpa using (hw i).2) :
        (sites (w i)).card ≤ d)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (hc _) (by positivity : 0 ≤ (d:ℝ)*b)).trans_eq (by ring)

variable [Fintype X]

def overlap (w : ι → Word X) (u : κ → Word X) (c : ι → ℂ) (f : κ → ℂ) :=
  ∑ i, ∑ j, shared (w i) (u j) (c i) (f j) • wordOp (w i ++ u j)

theorem overlap_bound (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : ∀ i, 0 < (w i).length ∧ (w i).length ≤ d)
    (hv : ∀ j, 0 < (u j).length ∧ (u j).length ≤ e)
    (hc : ∀ x, ∑ i, cost (w i) (c i) x ≤ a) (hf : ∀ x, ∑ j, cost (u j) (f j) x ≤ b) :
    Budget (d+e) ((d:ℝ)*a*b+e*b*a) (overlap w u c f) := by
  refine ⟨by positivity,ι × κ,inferInstance,fun p => w p.1 ++ u p.2,
    fun p => shared (w p.1) (u p.2) (c p.1) (f p.2),?_,?_,?_⟩
  · rintro ⟨i,j⟩
    rw [List.length_append]
    exact ⟨Nat.add_pos_left (hw i).1 _,Nat.add_le_add (hw i).2 (hv j).2⟩
  · intro x
    rw [Fintype.sum_prod_type]
    apply (sum_le_sum fun i _ => sum_le_sum fun j _ => shared_le x (w i) (u j) (c i) (f j)).trans
    simp only [sum_add_distrib]
    exact add_le_add (touch_sum hw hc hb hf x)
      (sum_comm.trans_le (touch_sum hv hf ha hc x))
  rw [Fintype.sum_prod_type]
  rfl

theorem ad_overlap (w : ι → Word X) (u : κ → Word X) (c : ι → ℂ) (f : κ → ℂ) :
    adOp (∑ i, c i • wordOp (w i)) (∑ j, f j • wordOp (u j)) =
      overlap w u c f - overlap u w f c := by
  rw [adOp,overlap,overlap,Finset.sum_comm (s := (univ : Finset κ)) (t := (univ : Finset ι))]
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,wordOp_append]
  rw [sum_comm (s := (univ : Finset κ)) (t := (univ : Finset ι)),← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hd : Disjoint (sites (w i)) (sites (u j))
  · simp [shared,hd,hd.symm,(separated_words hd).eq,mul_comm (f j) (c i)]
  have he : ¬ Disjoint (sites (u j)) (sites (w i)) := fun h => hd h.symm
  simp [shared,hd,he,mul_comm (f j) (c i)]

theorem Budget.ad {A B : Op X} (ha : Budget d a A) (hb : Budget e b B) :
    Budget (d+e) (2*((d:ℝ)+e)*a*b) (adOp A B) := by
  obtain ⟨h₀,ι,hι,w,c,hw,hc,rfl⟩ := ha
  obtain ⟨h₁,κ,hκ,u,f,hv,hf,rfl⟩ := hb
  rw [ad_overlap]
  exact ((overlap_bound h₀ h₁ hw hv hc hf).sub (overlap_bound h₁ h₀ hv hw hf hc)).mono
    (by omega) (by linarith)

end XY.Square.Pulse
