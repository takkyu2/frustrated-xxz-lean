module

public import XXZ.DensityDrive

/-!
# Exact conditional readout of the occupation at a site
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}

variable {a : Series t K μ η} {F : ℕ → Spot}
variable {ι : Type} [Fintype ι] {u : κ → Waves a} {r : ℝ}

open Coins
variable {D : ℝ}
variable {s : Scale κ C}

variable {L : ℕ} {g : Site L → Waves a} {l : Scale (Site L) C}
variable {h E : ℝ} {x : Cell} {b : Bool}

theorem report_num {v : Option κ → Wave X} {n : ℕ} (hn : 0 < n)
    (hr : Upper.Plain (v none)) (x : X) (j : κ) :
    ∑ α : Outcome κ n, out (α j) * XY.pair (pureMoments (report n v α)) x x =
      (br (hop x x *ᵥ v none) (v (some j))).re := by
  simp only [number_pair,report_sq,mul_sum,br,Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [number_action]
  cases h : σ x
  · simp
  simp only [ite_true,hr σ,Complex.mul_re,plain_im hr,zero_mul,sub_zero]
  rw [← coord_val v none σ,← coord_val v (some j) σ,← mul_mul_mul_comm,
    ← sq,← mark,← signal,← amp_mean (signal_bound v σ) hn j,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def reading (s : Scale κ C) (u : κ → Waves a) (p : ℕ × ℕ) (j : κ) (x : Cell) :=
  ∑ α, coef s u p α j * XY.pair (pureMoments (tests s u p α)) (pos a p x) (pos a p x)

set_option maxHeartbeats 500000 in
theorem Bundle.number (hu : Bundle a u C) (s : Scale κ C)
    (p : ℕ × ℕ) (j : κ) (x : Cell) :
    reading s u p j x = (br (located (a.p p.2) (Pulse.occ x) 0) (u j p.2)).re := by
  obtain ⟨k,i⟩ := p
  let r := s.r k
  have he := report_num (s.length k) (entries_plain a u r i) (project (a.p i).L x) j
  rw [entries_cross] at he
  have hd : 0 < reserve a u r i * r :=
    mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hu.reserve_lb (s.small k) i))
      (s.positive k)
  unfold reading
  apply mul_left_cancel₀ hd.ne'
  have hf (α : Outputs s (k,i)) :
      reserve a u r i * r * coef s u (k,i) α j = out (α j) := mul_div_cancel₀ _ hd.ne'
  rw [mul_sum]
  simp_rw [← mul_assoc,hf]
  simp only [located,act,Pulse.occ,Pulse.letter,Pi.mul_apply,shiftMap,project_zero,zero_add]
  exact he

theorem located_jump (q : Box t K μ) (y x z : Cell) :
    located q (Pulse.jump x z) y =
      located q (Pulse.occ (y+x)) 0 - located q (Pulse.occ (y+z)) 0 := by
  rw [Pulse.jump,located_sub]
  simp only [located,act,Pulse.occ,Pulse.letter,Pi.mul_apply,shiftMap,project_zero,zero_add,project_add]

theorem Bundle.jump_delta (hg : Bundle a g C) (l : Scale (Site L) C)
    (r : ℝ) (j : Site L)
    (hj : Shadow a (Pulse.jump x (x+step b)) (basePt L x j) C (g j)) :
    Tendsto (fun p => if seam L j b then 0 else r *
      (reading l g p j (liftSite L j) - reading l g p j (liftSite L (j + project L (step b)))))
      iter (𝓝 (if seam L j b then 0 else r * residue t K μ (Pulse.jump x (x+step b)) η)) := by
  by_cases he : seam L j b
  · simp only [he,ite_true]; exact tendsto_const_nhds
  have hr := hj.reads
  simp only [located_jump,sub_br,Complex.sub_re] at hr
  simp only [ite_eq_right he,hg.number]
  rw [off_seam j b he]
  have h₁ : basePt L x j + (x+step b) = liftSite L j + step b := by
    rw [basePt,← add_assoc,sub_add_cancel]
  have h₂ : basePt L x j + x = liftSite L j := sub_add_cancel _ _
  simp only [h₁,h₂] at hr
  exact (hr.comp iter_i).const_mul r

end XY.Square.Selection
