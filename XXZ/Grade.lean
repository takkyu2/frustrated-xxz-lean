module

public import XXZ.AlignedChoice
public import XXZ.UniqueZero

/-!
# Preservation of integer charge under the local polynomial calculus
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

variable {k l : ℤ} {η : State}

inductive Grade (k : ℤ) : Spot → Prop where
  | zero : Grade k 0
  | atom (u : Word Cell) : XY.diff u = k → Grade k (atWord u)
  | plus {A B : Spot} : Grade k A → Grade k B → Grade k (A+B)
  | scale {A : Spot} : Grade k A → ∀ z : ℂ, Grade k (z • A)

namespace Grade

theorem sub (h : Grade k A) (g : Grade k B) : Grade k (A-B) := by
  simpa [sub_eq_add_neg] using h.plus (g.scale (-1))

theorem sum {ι : Type} {F : ι → Spot} (s : Finset ι) (h : ∀ i ∈ s, Grade k (F i)) :
    Grade k (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).plus (ih fun j hj => h j (mem_insert_of_mem hj))

theorem times (h : Grade k A) (g : Grade l B) : Grade (k+l) (A*B) := by
  induction h with
  | zero => rw [zero_mul]; exact zero
  | atom u hu =>
    induction g with
    | zero => rw [mul_zero]; exact zero
    | atom v hv => rw [← atWord_cat]; exact atom _ (by rw [diff_add,hu,hv])
    | plus _ _ ha hb => rw [mul_add]; exact ha.plus hb
    | scale _ c ha => rw [mul_smul_comm]; exact ha.scale _
  | plus _ _ ha hb => rw [add_mul]; exact ha.plus hb
  | scale _ c ha => rw [smul_mul_assoc]; exact ha.scale _

theorem adj (h : Grade k A) : Grade (-k) (star A) := by
  induction h with
  | zero => rw [star_zero]; exact zero
  | atom u hu => rw [atWord_adj]; exact atom _ (by rw [Upper.adj_charge,hu])
  | plus _ _ ha hb => rw [star_add]; exact ha.plus hb
  | scale _ c ha => rw [star_smul]; exact ha.scale _

theorem single (u : Cell) (b : Bool) :
    Grade (if b then 1 else -1) (letter u b) := by
  rw [letter_eq]
  exact atom _ (by simp [XY.diff])

theorem step_letter (t K μ : ℝ) (u : Cell) (b : Bool) :
    Grade (if b then 1 else -1) (heat t K μ (letter u b)) := by
  let H (i : Index) (a : Cell) := atWord (hit u i a) * letter u b - letter u b * atWord (hit u i a)
  have he : heat t K μ (letter u b) =
      ∑ i, Expansion.field t K μ 0 i • ∑ a ∈ support i, H i a := by
    have hu : hamiltonian t K μ = Expansion.total (Expansion.field t K μ 0) := by
      funext L
      simp [field_total,fieldOp]
    unfold heat
    rw [hu]
    funext L x
    change adOp _ (ladder (shiftMap L x u) b) = _
    rw [onSites,ad_letter]
    simp [H,atWord,letter,adOp]
  rw [he]
  refine sum _ fun i _ => ?_
  by_cases hi : Expansion.field t K μ 0 i = 0
  · rw [hi,zero_smul]; exact zero
  apply scale
  refine sum _ fun a _ => ?_
  have hh : Grade 0 (atWord (hit u i a)) :=
    atom _ (by rw [hit,diff_relabel]; exact field_neutral t K μ i hi)
  have hl := single u b
  exact (show Grade _ (atWord (hit u i a) * letter u b) by
    simpa using hh.times hl).sub (by simpa using hl.times hh)

theorem step (ha : Grade k A) (t K μ : ℝ) : Grade k (heat t K μ A) := by
  induction ha with
  | zero => rw [map_zero]; exact zero
  | atom u hu =>
    subst k
    induction u with
    | nil =>
      simp only [atWord_one,heat,localD_eq,mul_one,one_mul,sub_self]
      exact zero
    | cons i u ih =>
      obtain ⟨x,b⟩ := i
      rw [atWord_step,heat,d_mul,Expansion.diff_cons]
      exact ((step_letter t K μ x b).times (atom _ rfl)).plus ((single x b).times ih)
  | plus _ _ ha hb => rw [map_add]; exact ha.plus hb
  | scale _ c ha => rw [heat,d_smul]; exact ha.scale _

theorem act (ha : Grade k A) (t K μ : ℝ) (p : P) : Grade k (actP t K μ p A) := by
  induction p using poly_ind with
  | hc a => rw [act_const]; simpa using ha.scale a
  | ha p q ih ik => rw [act_sum]; exact ih.plus ik
  | hx p ih => rw [act_mul,act_X]; exact ih.step _ _ _

theorem same (ha : Grade 0 A) (hw : Minimizes t K μ ω) (hv : Minimizes t K μ η)
    (he : Selection.Agrees ω η) :
    measureAt t K μ ω A = measureAt t K μ η A := by
  suffices ∀ c : ℂ, measureAt t K μ ω (c • A) = measureAt t K μ η (c • A) by simpa using this 1
  induction ha with
  | zero => simp
  | atom u hu =>
    intro c
    change sensor t K μ _ (orbit _) = sensor t K μ _ (orbit _)
    rw [map_smul orbit,orbit_atWord,(sensor_spec hw).2,(sensor_spec hv).2,he u hu]
  | plus _ _ ha hb =>
    intro c
    rw [smul_add,map_add,map_add,ha,hb]
  | scale _ c ha =>
    intro r
    rw [smul_smul]; exact ha _

theorem full_same (ha : Grade k A) (hw : Minimizes t K μ ω) (hv : Minimizes t K μ η)
    (he : Selection.Agrees ω η) : full t K μ ω A = full t K μ η A := by
  apply LinearMap.ext
  intro p
  exact (show Grade 0 (star A * actP t K μ p A) by
    simpa using ha.adj.times (ha.act t K μ p)).same hw hv he

end Grade


end XY.Square.Pulse
