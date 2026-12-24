module

public import J1J2.SurfaceMean

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace Surface

variable {L : ℕ} {t K g : ℝ} {ω : State} {ψ : Wave (Site L)}

def sites (x : Cell) (i : Bool) : Cell := if i then x else 0

theorem block_sub (L : ℕ) (f g : Site L → ℂ) :
    block L f - block L g = block L (fun i => f i - g i) := by
  simp only [block,smul_sub,sum_sub_distrib]

theorem local_cost (h : Local ω) (L : ℕ) (x : Cell) (w : Word Bool) :
    |(approx ω L (relabel (sites x) w)).re - (mean L ω (relabel (sites x) w)).re| ≤
      block L (seamCost L x) := by
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  rw [approx,sampleBox,block_apply,mean,block_sub]
  refine (norm_block _ _).trans (block_le _ ?_)
  intro i
  simp only [pull_apply,relabel_comp]
  rw [seamCost]
  split
  · rename_i hi
    have he : (liftSite L) ∘ (Equiv.addLeft i).toEmbedding ∘ project L ∘ sites x =
        (liftSite L i + ·) ∘ sites x := by
      funext b
      cases b
      · simp [sites]
      exact hi
    rw [he,sub_self,norm_zero]
  exact (norm_sub_le _ _).trans ((add_le_add (h.bound _) (h.bound _)).trans_eq (by norm_num))

theorem origin (L : ℕ) : block L (seamCost L 0) = 0 := by
  have h : seamCost L 0 = fun _ => 0 := by ext; simp [seamCost]
  rw [h,block_const]

theorem edge_cost (h : Local ω) (L : ℕ) (t K : ℝ) (x : Cell) :
    |bondMean t K (approx ω L) x - bondMean t K (mean L ω) x| ≤
      (2*|t| + |K|)*block L (seamCost L x) := by
  have he (y : Cell) : |pair (approx ω L) 0 y - pair (mean L ω) 0 y| ≤
      block L (seamCost L y) :=
    local_cost h L y [(false,true),(true,false)]
  have hp := he 0
  rw [origin,abs_nonpos_iff,sub_eq_zero] at hp
  have hj : |joint (approx ω L) 0 x - joint (mean L ω) 0 x| ≤
      block L (seamCost L x) :=
    local_cost h L x [(false,true),(false,false),(true,true),(true,false)]
  simp only [bondMean,hp]
  rw [add_sub_add_comm,← mul_sub,← mul_sub,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (he x) (by positivity))
    (mul_le_mul_of_nonneg_left hj (abs_nonneg _))

end Surface
end FrustratedXXZ
