module

public import J1J2.BoundarySpin

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix
open scoped ComplexOrder

variable {L : ℕ} {t K g : ℝ} {ψ : Wave (Site L)} {h : Even (L+3)}
  {u : Site L}

/-- The crossing part of the ground-state equation is nonpositive. The
strictly positive residual coefficient 1-2g forces each axial term to vanish. -/
theorem normal_zero (hp : ((line h false u).pack ψ).PosSemidef)
    (hm : BoxGround t K g ψ) (ht : 0 < t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (x : Site L) {v} (hv : (line h false u).pack ψ *ᵥ v = 0) :
    probe (line h false u) ψ v (edgeH t K x (x + shift L false)) = 0 := by
  let d := line h false u
  let p := shift L false
  let q := shift L true
  let f := probe d ψ v
  let A y := f (edgeH t K y (y+p))
  let B y z := f (edgeH (-t) K y z)
  have ha (y) : A y ≤ 0 := by
    by_cases he : near false u y ↔ near false u (y+p)
    · exact ((internal_edge d rfl hp t K (neighbor_ne L y false) he).1 _ hv).le
    exact (normal_edge hp ht hk y he).1 v
  have hz (y) : probe d ψ v (edgeH t K y (y + shift L true)) = 0 :=
    (internal_edge d rfl hp t K (neighbor_ne L y true) (near_tangent false u y).symm).1 _ hv
  have he := probe_eigen hm.eigen hv
  rw [boxH,probe_add,probe_smul,layerH,layerH,probe_sum,probe_sum] at he
  simp only [probe_sum] at he
  rw [sum_diagonals B,Fintype.sum_bool] at he
  change (∑ y, probe d ψ v (edgeH t K y (y + shift L true))) +
    (∑ y, A y) + g * diagonals B false = 0 at he
  simp only [hz,Finset.sum_const_zero,zero_add] at he
  have hb : ∑ y, (A y + A (y+q) + (B y (y+p+q) + B (y+q) (y+p))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro y _
    have hj : A y + f (edgeH t K (y+q) (y+p+q)) + B y (y+p+q) +
        B (y+q) (y+p) ≤ 0 := probe_square hp ht hk hv y
    unfold A
    rw [add_right_comm y q p,← add_assoc]
    exact hj
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    show (∑ y, A (y+q)) = ∑ y,A y from Equiv.sum_comp (Equiv.addRight q) A] at hb
  change (∑ y, A y) + (∑ y, A y) + diagonals B false ≤ 0 at hb
  have hs : ∑ y, A y = 0 := by
    refine le_antisymm (Finset.sum_nonpos (fun y _ => ha y)) ?_
    apply le_of_mul_le_mul_left _ (show 0 < 1-2*g by linarith)
    linarith only [mul_nonpos_of_nonneg_of_nonpos hg hb,he]
  exact (Finset.sum_eq_zero_iff_of_nonpos (fun y _ => ha y)).mp hs x (Finset.mem_univ _)

theorem stable_hamiltonian (hp : ((line h false u).pack ψ).PosSemidef)
    (hm : BoxGround t K g ψ) (ht : 0 < t) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) :
    boxH L t K g ∈ stableHalf (line h false u) ψ := by
  let d := line h false u
  let R := stableHalf d ψ
  let p := shift L false
  let q := shift L true
  have hc (x) (hx : ¬ (near false u x ↔ near false u (x+p))) :
      Knows R x ∧ Knows R (x+p) :=
    (normal_edge hp ht hk x hx).2 (fun _ hv => normal_zero hp hm ht hk hg hu x hv)
  have hn (x) : RightAction d ψ (edgeH t K x (x+p)) := by
    by_cases hx : near false u x ↔ near false u (x+p)
    · exact (internal_edge d rfl hp t K (neighbor_ne L x false) hx).2
    exact RightAction.stable ((hc x hx).1.edge (hc x hx).2 t K)
  have ht' (x) : RightAction d ψ (edgeH t K x (x+q)) :=
    (internal_edge d rfl hp t K (neighbor_ne L x true) (near_tangent false u x).symm).2
  have hf (x) : RightAction d ψ (edgeH (-t) K x (x+p+q)) ∧
      RightAction d ψ (edgeH (-t) K (x+q) (x+p)) := by
    have hx := near_tangent false u x
    have hy := near_tangent false u (x+p)
    by_cases he : near false u x ↔ near false u (x+p)
    · exact ⟨(internal_edge d rfl hp (-t) K (face_ne x false).1 (he.trans hy.symm)).2,
        (internal_edge d rfl hp (-t) K (face_ne x false).2 (hx.trans he)).2⟩
    have he' : ¬ (near false u (x+q) ↔ near false u (x+q+p)) := by
      rw [add_right_comm x q p]
      exact fun h => he (hx.symm.trans (h.trans hy))
    obtain ⟨ha,hb⟩ := hc x he
    obtain ⟨hc',hd⟩ := hc (x+q) he'
    rw [add_right_comm x q p] at hd
    exact ⟨RightAction.stable (ha.edge hd (-t) K),RightAction.stable (hc'.edge hb (-t) K)⟩
  refine RightAction.of_eigen ?_ hm.eigen
  rw [boxH,layerH,layerH]
  refine RightAction.add (RightAction.sum _ _ ?_) (RightAction.smul (RightAction.sum _ _ ?_) _)
  · intro a
    apply RightAction.sum
    cases a
    · exact hn
    exact ht'
  intro a
  apply RightAction.sum
  intro x
  cases a
  · rw [diagStep,ite_eq_right (by decide),project_add,← add_assoc]
    exact (hf x).1
  rw [diagStep,ite_eq_left rfl,project_sub]
  change RightAction d ψ (edgeH _ _ x (x+(p-q)))
  convert (hf (x-q)).2 using 2 <;> abel

end FrustratedXXZ
