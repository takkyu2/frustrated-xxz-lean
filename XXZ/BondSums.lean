module

public import XXZ.SpinFlow

/-!
# The isotropic Hamiltonian as a sum of bond operators and the uniform field
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {S : Type} [Fintype S] {i j k : S}
variable {L : ℕ} {t μ : ℝ}

def edges (L : ℕ) := ∑ i : Site L, ∑ d : Bool, edge i (i+project L (step d))

theorem shifted_num (L : ℕ) (d : Bool) :
    (∑ i : Site L, hop (i+project L (step d)) (i+project L (step d))) = numOp (Site L) :=
  Equiv.sum_comp (Equiv.addRight (project L (step d))) (fun i => hop i i)

theorem tilt_sum (L : ℕ) :
    (∑ i : Site L, ∑ d : Bool, Disk.tilt i (i+project L (step d))) =
      (4:ℝ) • numOp (Site L) - (2:ℝ) • interaction L := by
  simp only [Disk.tilt,sum_sub_distrib,sum_add_distrib,← smul_sum,interaction,densityBond]
  rw [sum_comm (f := fun (i : Site L) (d : Bool) =>
    hop (i+project L (step d)) (i+project L (step d)))]
  simp only [shifted_num,Fintype.sum_bool,sum_add_distrib]
  unfold numOp
  rw [← Complex.coe_smul,← Complex.coe_smul]
  push_cast
  module

theorem edge_sum (L : ℕ) :
    edges L = (∑ i, ∑ d, (bond L i d + (bond L i d)ᴴ)) +
      ((4:ℝ) • numOp (Site L) - (2:ℝ) • interaction L) := by
  simp only [edges,edge,bond,hop_adj,← tilt_sum,sum_add_distrib]

theorem base_iso (t μ : ℝ) (L : ℕ) : base t (2*t) μ L =
    t • edges L + (μ-4*t) • numOp (Site L) := by
  rw [edge_sum]
  simp only [base,Pi.neg_apply,hamiltonian,sum_sub_distrib,← smul_sum,numOp,← Complex.coe_smul]
  push_cast
  module

theorem out_of_bond (h : k ≠ i) (g : k ≠ j) : Commute (sx k) (edge i j) := by
  have he (i j : S) (h : k ≠ i) (g : k ≠ j) : Commute (sx k) (hop i j) :=
    (xl h _).mul_right (xl g _)
  have hn := he i i h h
  have hm := he j j g g
  unfold edge Disk.tilt
  exact ((he i j h g).add_right (he j i g h)).add_right
    ((hn.add_right hm).sub_right ((hn.mul_right hm).smul_right _))

theorem edge_source (h : i ≠ j) : edge i j * (∑ k, sx k) - (∑ k, sx k) * edge i j =
    jy i j + jy i j := by
  rw [Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  have hh : ∀ k ∉ ({i,j} : Finset S), edge i j * sx k - sx k * edge i j = 0 := by
    intro k hk
    simp only [mem_insert,mem_singleton,not_or] at hk
    exact sub_eq_zero.mpr (out_of_bond hk.1 hk.2).symm.eq
  rw [← sum_subset (subset_univ {i,j}) (fun k _ hk => hh k hk),Finset.sum_pair h,comm_edge h]
  conv_lhs =>
    rhs
    rw [edge_flip,comm_edge h.symm,jy_flip h.symm]

theorem num_source (S : Type) [Fintype S] :
    numOp S * (∑ k, sx k) - (∑ k, sx k) * numOp S = -(∑ i, sy i) := by
  simpa [XY.transverse,sx,Upper.skew_eq,sy,ladder_adj] using Upper.comm_bias S

theorem comm_all (t μ : ℝ) (L : ℕ) :
    base t (2*t) μ L * (∑ k, sx k) - (∑ k, sx k) * base t (2*t) μ L =
      (2*t) • (∑ d : Bool, ∑ i : Site L, jy i (i+project L (step d))) -
      (μ-4*t) • ∑ i : Site L, sy i := by
  have he : edges L * (∑ k, sx k) - (∑ k, sx k) * edges L =
      (2:ℝ) • (∑ d : Bool, ∑ i : Site L, jy i (i+project L (step d))) := by
    rw [edges,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib]
    conv_rhs => rw [sum_comm,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib,smul_sum]
    exact sum_congr rfl fun d _ => by rw [edge_source (neighbor_ne L i d),two_smul]
  rw [base_iso,add_mul,mul_add,add_sub_add_comm,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,mul_smul_comm,← smul_sub,← smul_sub,num_source,he]
  module


end Iso

end XY.Square.Pulse
