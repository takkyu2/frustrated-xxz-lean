module

public import XXZ.LagHeat
public import XXZ.OddFit

/-!
# Decay of every individual ladder covariance in the maximal state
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

open Spectral
variable {z : ℂ} {D E : Spot}

variable {X : Type} [Fintype X] {q : Box t K μ} {s : Series t K μ η}
  {h δ : ℝ} {L : ℕ} {φ : Wave (Site L)}

open Polynomial in
theorem lag_silent (hs : ∀ i, PureField (s.p i)) (hr : Zone t K)
    (hw : Minimizes t K μ η) (ha : Drive d A) (hz : Silent t K μ η A) :
    Tendsto (lagMass s A) iter (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨p,hp⟩ := (ha.realizes hw).odd_near (hz.limit hw ha) (show 0 < ε/2 by positivity)
  let B := actP t K μ (p.comp (X^2)) A
  have hb : PatchOp B := ha.patch.act ..
  have hm : actP t K μ (1-odd p) A = A - heat t K μ B := by
    have hu : actP t K μ (1-odd p) A = A - actP t K μ (odd p) A := by
      rw [actP,map_sub,map_one]; rfl
    rw [hu,odd,act_mul,act_X]
  have hv := size_act _ _ _ _ _ (1-odd p) hw ha.patch
  rw [hm] at hv
  have hl := ((s.mass hw (ha.patch.sub (hb.heat t K μ)) (fun _ => 0)).comp iter_i).add
    (lag_heat hs hr hw hb)
  rw [add_zero,hv] at hl
  filter_upwards [hl.eventually (gt_mem_nhds hp)] with p hq
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ lagMass s A p from mass_nonneg _)]
  exact (lag_close (hs p.2) hr p.1 A (heat t K μ B)).trans_lt ((lt_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp hq)

def through (q : Box t K μ) (n : ℕ) := Upper.kernel q.H (duration n + duration n)

theorem PureField.through (hq : PureField q) (hr : Zone t K) (n : ℕ) :
    Upper.Flow q.v (Iso.through q n) :=
  hq.flow hr (add_nonneg (duration_pos n).le (duration_pos n).le)

theorem through_eq (q : Box t K μ) (n : ℕ) :
    through q n = Upper.kernel q.H (duration n) * Upper.kernel q.H (duration n) :=
  (Upper.kernel_mul (changed_self ..) ..).symm

theorem through_read (q : Box t K μ) (n : ℕ) (A B : Spot) :
    ev q.v ((A q.L 0)ᴴ * through q n * B q.L 0) = br (delayed q n A) (delayed q n B) := by
  rw [delayed,delayed,Selection.act,Selection.act,br_adj,
    (Upper.kernel_symm (show q.H.IsHermitian from changed_self ..) _).eq,mulVec_mulVec,← through_eq,
    br_adj,mulVec_mulVec,mulVec_mulVec,br_ev,mul_assoc]

theorem gamma_delay (q : Box t K μ) (n : ℕ) (i j : Cell) :
    Upper.corrY q.v (through q n) (project q.L i) (project q.L j) =
      (br (delayed q n (exciter false i)) (delayed q n (exciter false j))).re := by
  have he (i) : exciter false i q.L 0 = Upper.skew (project q.L i) := by
    simp [exciter,letter,shiftMap,Upper.skew_eq]
  rw [← through_read,he,he,Upper.skew_adj,neg_mul,neg_mul,ev_neg,
    Upper.corrY,Upper.cov,Upper.skew_ev q.real,zero_mul,zero_sub]

theorem gamma_limit (hs : ∀ i, PureField (s.p i)) (hr : Zone t K)
    (hw : AlignedState t K μ η) (i j : Cell) :
    Tendsto (fun p : ℕ × ℕ => Upper.corrY (s.p p.2).v (through (s.p p.2) p.1)
      (project (s.p p.2).L i) (project (s.p p.2).L j)) iter (𝓝 0) := by
  have he (i) := (lag_silent hs hr hw.minimum (drive false i) (hw.skew hr.pos i)).sqrt
  have hu := (he i).mul (he j)
  rw [Real.sqrt_zero,zero_mul] at hu
  apply squeeze_zero_norm _ hu
  intro p
  rw [Real.norm_eq_abs,gamma_delay]
  exact br_abs ..


end Iso

end XY.Square.Pulse
