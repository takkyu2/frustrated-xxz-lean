module

public import XXZ.LogGrowth
public import XXZ.CurrentBounds

/-!
# Word expansions with a uniform local norm on each site
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X} {a b : ℝ} {d e : ℕ}


theorem word_norm (w : Word X) : ‖wordOp w‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact word_contracts w x

def cost (w : Word X) (c : ℂ) (x : X) := if x ∈ sites w then ‖c‖ else 0

def Budget (d : ℕ) (a : ℝ) (A : Op X) :=
  0 ≤ a ∧ ∃ (ι : Type) (_ : Fintype ι) (w : ι → Word X) (c : ι → ℂ),
    (∀ i, 0 < (w i).length ∧ (w i).length ≤ d) ∧
    (∀ x, ∑ i, cost (w i) (c i) x ≤ a) ∧ A = ∑ i, c i • wordOp (w i)

omit [Fintype X] in
theorem cost_nn (w : Word X) (c : ℂ) (x : X) : 0 ≤ cost w c x := by
  unfold cost
  split <;> positivity

namespace Budget

theorem zero (d : ℕ) : Budget d 0 (0:Op X) :=
  ⟨le_rfl,Empty,inferInstance,Empty.elim,Empty.elim,by simp⟩

theorem mono (ha : Budget d a A) (hd : d ≤ e) (h : a ≤ b) : Budget e b A := by
  obtain ⟨h₀,ι,hι,w,c,hw,hc,he⟩ := ha
  exact ⟨h₀.trans h,ι,hι,w,c,fun i => ⟨(hw i).1,(hw i).2.trans hd⟩,
    fun x => (hc x).trans h,he⟩

theorem adj (ha : Budget d a A) : Budget d a (Aᴴ) := by
  obtain ⟨h₀,ι,hι,w,c,hw,hc,rfl⟩ := ha
  refine ⟨h₀,ι,hι,fun i => adjW (w i),fun i => conj (c i),?_,?_,?_⟩
  · simpa [adjW,flipW] using hw
  · simpa [cost] using hc
  simp [conjTranspose_sum,conjTranspose_smul,word_adjW]

theorem plus (ha : Budget d a A) (hb : Budget e b B) :
    Budget (max d e) (a+b) (A+B) := by
  obtain ⟨h₀,ι,hι,w,c,hw,hc,rfl⟩ := ha
  obtain ⟨h₁,κ,hκ,v,f,hv,hf,rfl⟩ := hb
  refine ⟨by positivity,ι ⊕ κ,inferInstance,Sum.elim w v,Sum.elim c f,?_,?_,?_⟩
  · rintro (i|i)
    · exact ⟨(hw i).1,(hw i).2.trans (le_max_left _ _)⟩
    exact ⟨(hv i).1,(hv i).2.trans (le_max_right _ _)⟩
  · intro x
    rw [Fintype.sum_sum_type]
    exact add_le_add (hc x) (hf x)
  rw [Fintype.sum_sum_type]
  rfl

theorem scale (ha : Budget d a A) (z : ℂ) : Budget d (‖z‖*a) (z • A) := by
  obtain ⟨h₀,ι,hι,w,c,hw,hc,rfl⟩ := ha
  refine ⟨by positivity,ι,hι,w,fun i => z*c i,hw,?_,?_⟩
  · intro x
    have hh := mul_le_mul_of_nonneg_left (hc x) (norm_nonneg z)
    simpa [cost,norm_mul,mul_sum,mul_ite] using hh
  simp [smul_sum,smul_smul]

theorem neg (ha : Budget d a A) : Budget d a (-A) := by simpa using ha.scale (-1)

theorem sub (ha : Budget d a A) (hb : Budget e b B) :
    Budget (max d e) (a+b) (A-B) := by rw [sub_eq_add_neg]; exact ha.plus hb.neg

theorem bound (ha : Budget d a A) : ‖A‖ ≤ a * Fintype.card X := by
  obtain ⟨_,ι,hι,w,c,hw,hc,rfl⟩ := ha
  have he (i : ι) : ‖c i • wordOp (w i)‖ ≤ ∑ x, cost (w i) (c i) x := by
    let z := (w i).head (List.ne_nil_of_length_pos (hw i).1)
    have hz : z ∈ w i := List.head_mem _
    have hb := single_le_sum (f := cost (w i) (c i)) (fun _ _ => cost_nn _ _ _) (mem_univ z.1)
    rw [cost,ite_eq_left (mem_sites hz)] at hb
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (word_norm _)).trans hb
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun i _ => he i)).trans
  rw [sum_comm]
  exact (sum_le_sum (fun x _ => hc x)).trans_eq (by simp [mul_comm])

end Budget

end XY.Square.Pulse
