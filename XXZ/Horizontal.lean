module

public import XXZ.Damping

/-!
# Real transverse eigenbasis and the number of negative spins
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

open Finset NormedSpace
open scoped Matrix.Norms.Operator

def east : Mat := Matrix.of fun i j => if i && j then -1 else 1
def west : Mat := (1/2:ℂ) • east

theorem west_east : west * east = 1 := by
  ext i j; cases i <;> cases j <;> norm_num [east,west,Matrix.mul_apply]

theorem east_west : east * west = 1 := by
  simpa only [west,Matrix.mul_smul,Matrix.smul_mul] using west_east

variable {X : Type} [Fintype X]

def toX (X : Type) [Fintype X] := tensor (fun _ : X => west)
def ofX (X : Type) [Fintype X] := tensor (fun _ : X => east)

theorem x_left (X : Type) [Fintype X] : toX X * ofX X = 1 := by
  simp [toX,ofX,tensor_mul,west_east]

theorem x_right (X : Type) [Fintype X] : ofX X * toX X = 1 := by
  simp [toX,ofX,tensor_mul,east_west]

def horiz : Op X →+* Op X where
  toFun := fun A => toX X * A * ofX X
  map_zero' := by simp
  map_one' := by simp [x_left]
  map_add' := by simp [add_mul,mul_add]
  map_mul' A B := by
    simp only [mul_assoc]
    rw [← mul_assoc (ofX X) (toX X),x_right,one_mul]

theorem horiz_def (A : Op X) : horiz A = toX X * A * ofX X := rfl

theorem horiz_smul (c : ℂ) (A : Op X) : horiz (c • A) = c • horiz A := by
  simp [horiz_def]

theorem horiz_exp (A : Op X) : horiz (exp A) = exp (horiz A) := by
  apply map_exp
  change Continuous (fun A : Op X => toX X * A * ofX X)
  fun_prop

theorem site_smul (i : X) (M : Mat) (c : ℂ) :
    tensor (put i (c • M)) = c • tensor (put i M) := by
  ext σ τ
  simp only [tensor,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ
    (fun k => put i M k (σ k) (τ k)) (mem_univ i)]
  have e : (∏ k ∈ univ.erase i, put i (c • M) k (σ k) (τ k)) =
      ∏ k ∈ univ.erase i, put i M k (σ k) (τ k) :=
    prod_congr rfl fun k hk => by simp [put,(mem_erase.mp hk).1]
  rw [e]
  simp [put,mul_assoc]

theorem horiz_site (i : X) (M : Mat) :
    horiz (tensor (put i M)) = tensor (put i (west * M * east)) := by
  rw [horiz_def,toX,ofX,tensor_mul,tensor_mul]
  congr 1
  funext j
  by_cases he : j=i <;> simp [put,he,west_east]

theorem spin_site (i : X) (M : Mat) :
    changeBasis (tensor (put i M)) = tensor (put i (unr * M * rot)) := by
  rw [tensor_change]
  congr 1
  funext j
  by_cases he : j=i <;> simp [put,he,rot_left]

theorem horiz_ladder (i : X) (b : Bool) :
    horiz (ladder i b) = (if b then -Complex.I else Complex.I) • changeBasis (ladder i b) := by
  have he : west * unit b (!b) * east =
      (if b then -Complex.I else Complex.I) • (unr * unit b (!b) * rot) := by
    ext a c
    cases b <;> cases a <;> cases c <;> simp [west,east,unr,rot,unit,Matrix.mul_apply,
      div_mul_eq_mul_div,← mul_div_assoc] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [← local_ladder,horiz_site,spin_site,he,site_smul]

theorem horiz_hop (i j : X) : horiz (hop i j) = changeBasis (hop i j) := by
  rw [hop,map_mul,horiz_ladder,horiz_ladder,basis_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp

theorem horiz_H (t K μ : ℝ) (L : ℕ) :
    horiz (hamiltonian t K μ L) = changeBasis (hamiltonian t K μ L) := by
  simp only [hamiltonian,bond,hop_adj,interaction,densityBond,map_sum,map_add,map_sub,map_mul,
    horiz_smul,basis_sum,basis_add,basis_sub,basis_smul,horiz_hop,basis_mul]

def pauliZ : Mat := Matrix.diagonal fun i => if i then -1 else 1

theorem horiz_x (i : X) : horiz (ladder i false + (ladder i false)ᴴ) = tensor (put i pauliZ) := by
  have he : west * unit false true * east + west * unit true false * east = pauliZ := by
    ext a b; cases a <;> cases b <;> norm_num [west,east,unit,pauliZ,Matrix.mul_apply]
  rw [ladder_adj,Bool.not_false,map_add,← local_ladder,← local_ladder i true,
    horiz_site,horiz_site,Bool.not_true,Bool.not_false,← he]
  ext σ τ
  simp only [Matrix.add_apply,tensor,Matrix.of_apply]
  have ef (A : Mat) : (∏ k, put i A k (σ k) (τ k)) =
      A (σ i) (τ i) * ∏ k ∈ univ.erase i, (1:Mat) (σ k) (τ k) := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [put]
    exact prod_congr rfl fun k hk => by simp [put,(mem_erase.mp hk).1]
  rw [ef,ef,ef,Matrix.add_apply,add_mul]

theorem horiz_each (i : X) : tensor (put i pauliZ) =
    Matrix.diagonal (fun σ : Config X => if σ i then (-1:ℂ) else 1) := by
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    rw [tensor,Matrix.of_apply,Matrix.diagonal_apply_eq,← mul_prod_erase _ _ (mem_univ i)]
    have e : (∏ k ∈ univ.erase i, put i pauliZ k (σ k) (σ k)) = 1 :=
      prod_eq_one fun k hk => by simp [put,(mem_erase.mp hk).1]
    rw [e]; simp [put,pauliZ]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  rw [Matrix.diagonal_apply_ne _ h,tensor,Matrix.of_apply]
  apply prod_eq_zero (mem_univ k)
  by_cases he : k=i
  · subst k; simp [put,pauliZ,hk]
  simp [put,he,hk]

theorem horiz_transverse (X : Type) [Fintype X] :
    horiz (XY.transverse X) =
      Matrix.diagonal fun σ => (Fintype.card X:ℂ) - 2 * wt σ := by
  simp only [XY.transverse,map_sum,horiz_x,horiz_each]
  ext σ τ
  rw [Matrix.sum_apply]
  by_cases h : σ = τ
  · subst τ
    simp only [Matrix.diagonal_apply_eq]
    have e (i) : (if σ i then (-1:ℂ) else 1) = 1 - 2 * ((if σ i then 1 else 0 : ℕ):ℂ) := by
      cases σ i <;> norm_num
    simp only [e,sum_sub_distrib,← mul_sum,wt,Nat.cast_sum,sum_const,card_univ,nsmul_eq_mul,mul_one]
  simp [h]

end XY.Square.Disk
