module

public import XXZ.PatchDot

/-!
# A closed linear condition for absence of a stationary component
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r M R ε : ℝ}

variable {d : Bool}

variable {C : Spot}

structure Cheap (t K μ : ℝ) (ω : State) (F : ℕ → Spot) : Prop where
  patch : ∀ n, PatchOp (F n)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, size t K μ ω (F n) ≤ C
  vanishes : Tendsto (fun n => fare t K μ ω (F n)) atTop (𝓝 0)

def Silent (t K μ : ℝ) (ω : State) (A : Spot) :=
  ∀ F, Cheap t K μ ω F → Tendsto (fun n => dot t K μ ω A (F n)) atTop (𝓝 0)

theorem Turns.patches {z : ℂ} (h : Turns z A B) : PatchOp A ∧ PatchOp B := by
  induction h with
  | atom u => exact ⟨.atom _,(PatchOp.atom _).scale _⟩
  | plus _ _ ha hb => exact ⟨ha.1.plus hb.1,ha.2.plus hb.2⟩
  | scale _ _ ha => exact ⟨ha.1.scale _,ha.2.scale _⟩

theorem PatchOp.preimage (ha : PatchOp A) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ B, Turns z B A := by
  induction ha with
  | atom u =>
    have hn : factor z u ≠ 0 := by
      rw [factor,phase_constant hz]
      exact zpow_ne_zero _ (norm_pos_iff.mp (hz.symm ▸ zero_lt_one))
    exact ⟨_,by simpa only [inv_smul_smul₀ hn] using (Turns.atom (z := z) u).scale (factor z u)⁻¹⟩
  | plus _ _ ha hb =>
    obtain ⟨B,hB⟩ := ha
    obtain ⟨C,hC⟩ := hb
    exact ⟨_,hB.plus hC⟩
  | scale _ c ha =>
    obtain ⟨B,hB⟩ := ha
    exact ⟨_,hB.scale c⟩

namespace Silent

theorem zero (t K μ : ℝ) (ω : State) : Silent t K μ ω 0 := by
  intro F _
  simp [dot]

theorem add (h : Silent t K μ ω A) (k : Silent t K μ ω B) : Silent t K μ ω (A+B) := by
  intro F hf
  simpa only [dot_plus,add_zero] using (h F hf).add (k F hf)

theorem sub (h : Silent t K μ ω A) (k : Silent t K μ ω B) : Silent t K μ ω (A-B) := by
  intro F hf
  simp only [dot_sub]
  simpa only [sub_zero] using (h F hf).sub (k F hf)

theorem real (h : Silent t K μ ω A) (r : ℝ) : Silent t K μ ω (r • A) := by
  intro F hf
  simp only [dot_real]
  simpa only [mul_zero] using (h F hf).const_mul r

theorem sum {ι : Type} {F : ι → Spot} (s : Finset ι) (h : ∀ i ∈ s, Silent t K μ ω (F i)) :
    Silent t K μ ω (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero t K μ ω
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem close (hw : Minimizes t K μ ω) (ha : PatchOp A)
    (hh : ∀ ε : ℝ, 0 < ε → ∃ B, PatchOp B ∧ Silent t K μ ω B ∧ size t K μ ω (A-B) ≤ ε) :
    Silent t K μ ω A := by
  intro F hf
  obtain ⟨c,hc,hk⟩ := hf.bound
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨B,hb,hs,hn⟩ := hh ((ε/2)^2/(c+1)) (by positivity)
  rw [le_div_iff₀ (by positivity)] at hn
  filter_upwards [Metric.tendsto_nhds.mp (hs _ hf) (ε/2) (by positivity)] with n h
  have hu := (dot_cs hw (ha.sub hb) (hf.patch n)).trans
    ((mul_le_mul_of_nonneg_left (add_le_add_left (hk n) _) (size_nn hw (ha.sub hb))).trans hn)
  rw [dot_sub] at hu
  rw [Real.dist_eq,sub_zero] at h ⊢
  have hv := abs_le_of_sq_le_sq' hu (half_pos he).le
  rw [abs_lt] at h ⊢
  constructor <;> linarith

theorem from_phase {z : ℂ} (hw : Minimizes t K μ ω) (hz : ‖z‖ = 1)
    (h : Silent t K μ (phase z ω) A) (ht : Turns z A (Complex.I • B)) :
    Silent t K μ ω B := by
  intro F hf
  choose U hu using fun n => ((hf.patch n).scale Complex.I).preimage hz
  have hs (n) : size t K μ (phase z ω) (U n) = size t K μ ω (F n) :=
    ((hu n).adj.product (hu n)).read hz hw |>.trans (size_i ..)
  have he (n) : fare t K μ (phase z ω) (U n) = fare t K μ ω (F n) :=
    ((hu n).adj.product ((hu n).step hz _ _ _)).read hz hw |>.trans (fare_i ..)
  have hu' : Cheap t K μ (phase z ω) U := by
    exact ⟨fun n => (hu n).patches.1,by simp only [hs]; exact hf.bound,
      by simp only [he]; exact hf.vanishes⟩
  exact (h U hu').congr fun n => (ht.adj.product (hu n)).read hz hw |>.trans (dot_i ..)

end Silent

end XY.Square.Pulse
