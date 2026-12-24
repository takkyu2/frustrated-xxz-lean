module

public import XXZ.WallMap

/-!
# Existence of the exact change of basis by Banach contraction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped NNReal

abbrev Space (ι : Type) := PiLp 1 (fun _ : Index ι => ℂ)

def domain (D : ι → Index ι) := {x : Space ι | Tame D x.ofLp}

omit [DecidableEq ι] in
theorem closed (D : ι → Index ι) : IsClosed (domain D) := by
  have he : domain D = {x : Space ι | Invariant D x.ofLp} ∩
      {x : Space ι | ‖x‖ ≤ (Fintype.card ι : ℝ)/32} := by
    ext x
    change Tame D x.ofLp ↔ Invariant D x.ofLp ∧ ‖x‖ ≤ (Fintype.card ι : ℝ)/32
    rw [PiLp.norm_eq_of_L1]
    exact ⟨fun h => ⟨h.inv,h.cap⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [he]
  apply IsClosed.inter _ (isClosed_le continuous_norm continuous_const)
  simp only [Invariant,Set.ofPred_forall]
  apply isClosed_iInter
  intro p
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro F
  exact isClosed_eq (PiLp.continuous_apply _ _ _) (PiLp.continuous_apply _ _ _)

omit [DecidableEq ι] in
theorem metric (x y : Space ι) : dist x y = amount (x.ofLp - y.ofLp) := by
  rw [dist_eq_norm,PiLp.norm_eq_of_L1]
  rfl

theorem solve_in {D : ι → Index ι} (hr : Regular D) {a : ℝ} (ha : |a| ≤ 1/64)
    {P : Coeff ι → Prop} (hP : IsClosed {x : Space ι | P x.ofLp})
    (hp : P 0) (ht : ∀ x, Tame D x → P x → P (update D a x)) :
    ∃ v, Tame D v ∧ update D a v = v ∧ P v := by
  let f : Space ι → Space ι := fun x => WithLp.toLp 1 (update D a x.ofLp)
  have h0 : (0 : Space ι) ∈ domain D := by
    change Tame D 0
    exact ⟨fun _ _ _ => rfl,by simp [amount]; positivity⟩
  have hm : Set.MapsTo f (domain D) (domain D) := fun _ hx => maps hr ha hx
  have hc : ContractingWith (1/2 : ℝ≥0) (hm.restrict f _ _) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    change dist (f x.val) (f y.val) ≤ _ * dist x.val y.val
    rw [metric,metric]
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
      using shrinks hr ha (u := x.val.ofLp) (v := y.val.ofLp) x.property y.property
  obtain ⟨x,hx,hf,hl,_⟩ := ContractingWith.exists_fixedPoint' (closed D).isComplete hm hc
    h0 (edist_ne_top _ _)
  have hk (n : ℕ) : f^[n] 0 ∈ domain D ∧ P (f^[n] 0).ofLp := by
    induction n with
    | zero => exact ⟨h0,hp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hm ih.1,ht _ ih.1 ih.2⟩
  exact ⟨x.ofLp,hx,congrArg WithLp.ofLp (show f x = x from hf),
    hP.mem_of_tendsto hl (Eventually.of_forall fun n => (hk n).2)⟩

theorem solve {D : ι → Index ι} (hr : Regular D) {a : ℝ} (ha : |a| ≤ 1/64) :
    ∃ v, Tame D v ∧ update D a v = v := by
  obtain ⟨v,hv,he,_⟩ := solve_in hr ha (P := fun _ => True) (by simp) trivial
    (fun _ _ _ => trivial)
  exact ⟨v,hv,he⟩

end XY.Square.Walls
