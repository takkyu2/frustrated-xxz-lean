module

public import XXZ.UpRoots

/-!
# Transferring uniform polynomial estimates between two sampling lines
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper

open Complex Polynomial

def node (a : ℂ) (i : ℕ) : ℂ := a + i
def piece (k : ℕ) (a : ℂ) (i : ℕ) :=
  Lagrange.basis (Finset.range (k+1)) (node a) i

def jet (p : ℂ[X]) (z : ℂ) := ‖p.eval z‖ + ‖(derivative p).eval z‖

def weigh (k : ℕ) (a z : ℂ) (V : ℂ → ℝ) :=
  1 + ∑ i ∈ Finset.range (k+1), |V (node a i)| * jet (piece k a i) z

theorem weigh_pos (k : ℕ) (a z : ℂ) (V : ℂ → ℝ) : 0 < weigh k a z V := by
  refine add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => ?_)
  unfold jet
  positivity

variable {p q : ℂ[X]} {k : ℕ} {z w : ℂ} {r : ℝ}

theorem jet_add (p q : ℂ[X]) (z : ℂ) : jet (p+q) z ≤ jet p z + jet q z := by
  unfold jet
  rw [map_add,eval_add,eval_add]
  linarith only [norm_add_le (p.eval z) (q.eval z),
    norm_add_le ((derivative p).eval z) ((derivative q).eval z)]

theorem jet_smul (c : ℂ) (p : ℂ[X]) (z : ℂ) :
    jet (C c * p) z = ‖c‖ * jet p z := by
  simp [jet,derivative_mul,mul_add]

theorem jet_sum (f : ℕ → ℂ[X]) (s : Finset ℕ) (z : ℂ) :
    jet (∑ i ∈ s, f i) z ≤ ∑ i ∈ s, jet (f i) z := by
  induction s using Finset.induction_on with
  | empty => simp [jet]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (jet_add ..).trans (add_le_add le_rfl ih)

theorem interpolate (p : ℂ[X]) (k : ℕ) (hd : p.natDegree ≤ k) (a : ℂ) :
    p = ∑ i ∈ Finset.range (k+1), C (p.eval (node a i)) * piece k a i := by
  have hu : Function.Injective (node a) := by
    intro i j h
    exact_mod_cast add_left_cancel h
  have he : p.degree < ↑(Finset.range (k+1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt (natDegree_le_iff_degree_le.mp hd) (by exact_mod_cast Nat.lt_succ_self _)
  exact (Lagrange.eq_interpolate hu.injOn he).trans (Lagrange.interpolate_apply ..)

theorem grid (hd : p.natDegree ≤ k) (a z : ℂ) (V : ℂ → ℝ)
    (hr : 0 ≤ r) (h : ∀ i, ‖p.eval (node a i)‖ ≤ V (node a i) * r) :
    jet p z ≤ weigh k a z V * r := by
  conv => lhs; rw [interpolate p k hd a]
  rw [weigh,add_mul,one_mul,Finset.sum_mul]
  refine (jet_sum ..).trans ((Finset.sum_le_sum ?_).trans (le_add_of_nonneg_left hr))
  intro i _
  rw [jet_smul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((h i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr))
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

def size (k : ℕ) (z x : ℂ) := weigh k I x (fun w => (1+‖w‖^2) * spread k z w)

theorem size_pos (k : ℕ) (z x : ℂ) : 0 < size k z x := weigh_pos ..

theorem Free.jet_bound (h : Free p) (hd : p.natDegree ≤ k) (hz : 0 < z.im) (x : ℂ) :
    jet p x ≤ size k z x * ‖p.eval z‖ := by
  refine grid hd I x _ (norm_nonneg _) fun i => ?_
  apply (h.bound hd hz _).trans
  rw [mul_assoc]
  exact le_mul_of_one_le_left (mul_nonneg (spread_nonneg _ _ hz) (norm_nonneg _))
    (le_add_of_nonneg_right (sq_nonneg _))

def wr (p q : ℂ[X]) := derivative p * q - p * derivative q

theorem wr_degree (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    (wr p q).natDegree ≤ k+k := by
  have hf (f : ℂ[X]) (he : f.natDegree ≤ k) : (derivative f).natDegree ≤ k :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans he)
  exact (natDegree_sub_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (hf p hp) hq))
    (natDegree_mul_le.trans (Nat.add_le_add hp (hf q hq))))

theorem wr_bound (p q : ℂ[X]) (x : ℂ) :
    ‖(wr p q).eval x‖ ≤ jet p x * jet q x := by
  rw [wr,eval_sub,eval_mul,eval_mul]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,jet,jet]
  nlinarith only [mul_nonneg (norm_nonneg (p.eval x)) (norm_nonneg (q.eval x)),
    mul_nonneg (norm_nonneg ((derivative p).eval x)) (norm_nonneg ((derivative q).eval x))]

theorem wr_eval (hp : p.eval z ≠ 0) (hq : q.eval z ≠ 0) :
    (wr p q).eval z = (slope p z - slope q z) * p.eval z * q.eval z := by
  simp only [slope,wr,eval_sub,eval_mul]
  field_simp

end XY.Square.Upper
