module

public import XXZ.TorusTile

/-!
# A surface bound for replacing a torus by independent smaller tori
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Heat

open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {t K μ β r h : ℝ} {L M N : ℕ}
  {X Y I : Type} [Fintype X] [Fintype Y] {A B H : Op X}

def edgeOp (t K : ℝ) (i j : X) :=
  (-(t:ℂ)) • (hop i j + (hop i j)ᴴ) + (K:ℂ) • (hop i i * hop j j)

def localOp (t K μ : ℝ) (i : X) (nb : Bool → X) :=
  (∑ a, edgeOp t K i (nb a)) - (μ:ℂ) • hop i i

theorem local_sum (t K μ : ℝ) (L : ℕ) :
    hamiltonian t K μ L = ∑ i : Site L, localOp t K μ i (fun a => i + project L (step a)) := by
  simp only [hamiltonian,interaction,densityBond,bond,localOp,edgeOp,
    sum_add_distrib,sum_sub_distrib,← smul_sum]
  abel

theorem extend_pair (f : X ↪ Y) (i j : X) :
    extendOp f (hop i j) = hop (f i) (f j) := by
  simpa [hop] using extend_word f [(i,true),(j,false)]

theorem extend_loc (f : X ↪ Y) (i : X) (nb : Bool → X) :
    extendOp f (localOp t K μ i nb) = localOp t K μ (f i) (fun a => f (nb a)) := by
  simp only [localOp,edgeOp,extend_sub,extend_sum,extend_add,extend_smul,extend_mul,extend_adj,
    extend_pair]

theorem edge_bound {v : Wave X} (hv : mass v = 1) (t K : ℝ) (i j : X) :
    |(ev v (edgeOp t K i j)).re| ≤ 2*|t|+|K| := by
  have he : ‖ev v (hop i j)‖ ≤ 1 := by
    simpa [hop,pureMoments] using (moment_bound [(i,true),(j,false)] v).trans_eq hv
  have hf : ‖ev v (hop i i * hop j j)‖ ≤ 1 := by
    simpa only [pureMoments,joint_word] using
      (moment_bound [(i,true),(i,false),(j,true),(j,false)] v).trans_eq hv
  rw [edgeOp,ev_add,ev_smul,ev_smul,ev_add,ev_adjoint]
  apply (Complex.abs_re_le_norm _).trans
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans
      (by rw [Complex.norm_conj]; linarith)) (abs_nonneg _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hf

theorem one_cost (h : Multiple N L M) {v : Wave (Site N)} (hv : mass v = 1)
    (x : Site M) (i : Site L) (a : Bool) :
    |(ev v (edgeOp t K (tile h x i) (tile h x i + project N (step a)))).re -
      (ev v (edgeOp t K (tile h x i) (tile h x (i + project L (step a))))).re| ≤
      if seam L i a then 4*|t|+2*|K| else 0 := by
  split
  · exact (abs_sub _ _).trans ((add_le_add (edge_bound hv _ _ _ _)
      (edge_bound hv _ _ _ _)).trans_eq (by ring))
  rename_i hi
  rw [adjacent h x i a hi,sub_self,abs_zero]

end Heat

end XY.Square
