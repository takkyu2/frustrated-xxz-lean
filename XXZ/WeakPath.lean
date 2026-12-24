module

public import XXZ.WeakCone

/-!
# Moving a comparison from one edge to all pairs and windows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

theorem live_zero (hw : Minimizes t K μ ω) : live t K μ 0 ω = 0 := by
  have hz : PatchOp 0 := by simpa using ((drive true 0).sub (drive true 0)).patch
  refine le_antisymm ((live_le hw hz).trans ?_) (live_nn hw hz)
  simp [size,dot]

theorem live_flip (hw : Minimizes t K μ ω) (ha : Drive d A) :
    live t K μ (-A) ω = live t K μ A ω := by
  have hz : Drive d 0 := by simpa using ha.sub ha
  have he := live_para hw hz ha
  rw [zero_add,zero_sub,live_zero hw] at he
  linarith

def Path (t K μ : ℝ) (i j : Cell) := Weak t K μ (live t K μ (diff false i j))

theorem Path.symm (h : Path t K μ i j) : Path t K μ j i := by
  apply Weak.equal h
  intro ω hw
  simpa [diff] using (live_flip hw (diff_drive false i j)).symm

theorem Path.trans (h : Path t K μ i j) (k' : Path t K μ j k) : Path t K μ i k := by
  have hu := (Weak.add h k').scale (by norm_num : (0:ℝ) ≤ 2)
  have hg := (negative t K μ ((diff_drive false i j).sub (diff_drive false j k))).weak
  apply (hu.add hg).equal
  intro ω hw
  have hp := live_para hw (diff_drive false i j) (diff_drive false j k)
  rw [show diff false i j + diff false j k = diff false i k by
    unfold diff; rw [sub_add_sub_cancel]] at hp
  linarith only [hp]

theorem Region.step_path (h : Region t K μ) (i : Cell) (d : Bool) :
    Path t K μ i (i+step d) :=
  ⟨_,single_test t K μ i d,fun _ hw => add_le_of_nonpos_right (h.cap hw i),
    fun _ hw => by rw [hw.bill_eq h,add_zero]⟩

theorem Region.connect (h : Region t K μ) (i j : Cell) : Path t K μ i j := by
  let f := Path t K μ i
  have he (a x) : f (x+step a) = f x := by
    apply propext
    exact ⟨fun k => Path.trans k (h.step_path x a).symm,fun k => Path.trans k (h.step_path x a)⟩
  change f j
  rw [constant_of_steps f he j,← constant_of_steps f he i]
  apply Weak.equal (Can.constant t K μ 0).weak
  intro ω hw
  simp [diff,live_zero hw]

theorem Region.cost (h : Region t K μ) (i j : Cell) :
    Weak t K μ (fun ω => pairCost t K μ ω i j) := by
  apply ((positive t K μ (diff_drive true i j)).weak.add (h.connect i j)).relax
  · intro ω hw
    exact add_le_add (live_le hw (diff_drive ..).patch) (live_le hw (diff_drive ..).patch)
  intro ω hw
  have hh := ((hw.zeroX h.pos i).sub (hw.zeroX h.pos j)).residue_eq hw.minimum (diff_drive true i j)
  have hy := (hw.gradient h i j).residue_eq hw.minimum (diff_drive false i j)
  simp only [live,pairCost,hy,diff] at *
  rw [hh,sub_zero,sub_zero]

theorem Region.negative (h : Region t K μ) (i j : Cell) :
    Weak t K μ (fun ω => -(corr ω i j).re) := by
  by_cases he : i = j
  · subst j
    apply (Can.shift t K μ 0 (-1) 0).weak.equal
    intro ω hw
    rw [densityEnergy,← diag_pair hw.1 i]
    change _ = -pair ω i i
    ring
  apply (((h.cost i j).add (Can.constant t K μ (-4)).weak).scale (by norm_num : (0:ℝ) ≤ 1/8)).equal
  intro ω hw
  rw [pairCost_eq hw he]
  change _ = - pair ω i j
  ring

theorem Region.windows (h : Region t K μ) (F : Finset Cell) :
    Weak t K μ (fun ω => -window ω F) := by
  have ht := Weak.sum (G := fun i ω => ∑ j ∈ F, -(corr ω i j).re) F
    (fun i _ => Weak.sum (G := fun j ω => -(corr ω i j).re) F (fun j _ => h.negative i j))
  apply (ht.scale (by positivity : (0:ℝ) ≤ ((F.card : ℝ)^2)⁻¹)).equal
  intro ω _
  simp only [window,sum_neg_distrib,div_eq_inv_mul,mul_neg]


end Iso

end XY.Square.Pulse
