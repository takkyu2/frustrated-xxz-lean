module

public import XXZ.OddFit
public import XXZ.NoGrad

/-!
# Locality of odd filters and cofinite spatial decay for silent operators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r R ε : ℝ}

variable {d : Bool}

variable {C : Spot}

variable {η ξ : State} {x y : Cell}



theorem PatchOp.far_letter (ha : PatchOp A) (h : Minimizes t K μ ω) (b : Bool) :
    ∀ᶠ x in cofinite, measureAt t K μ ω (A * letter x b) =
      measureAt t K μ ω (letter x b * A) := by
  suffices ∀ᶠ x in cofinite, ∀ z : ℂ, measureAt t K μ ω (z • (A * letter x b)) =
      measureAt t K μ ω (z • (letter x b * A)) by
    filter_upwards [this] with x hx
    simpa using hx 1
  induction ha with
  | atom w =>
    have hn : ∀ᶠ x in cofinite, x ∉ sites w := (sites w).finite_toSet.compl_mem_cofinite
    filter_upwards [hn] with x hx z
    have he : Disjoint (sites w) (sites [(x,b)]) := by simpa [sites] using hx
    rw [letter_eq,← atWord_cat,← atWord_cat]
    change sensor t K μ _ (orbit _) = sensor t K μ _ (orbit _)
    rw [map_smul orbit,map_smul orbit,orbit_atWord,orbit_atWord,(sensor_spec h).2,(sensor_spec h).2,
      h.1.1.valid.swap he]
  | plus _ _ ha hb =>
    filter_upwards [ha,hb] with x hx hy z
    rw [add_mul,mul_add,smul_add,smul_add,map_add,map_add,hx,hy]
  | scale _ c ha =>
    filter_upwards [ha] with x hx z
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,hx]

theorem PatchOp.far_exciter (ha : PatchOp A) (h : Minimizes t K μ ω) (d : Bool) :
    ∀ᶠ x in cofinite, measureAt t K μ ω (A * exciter d x) =
      measureAt t K μ ω (exciter d x * A) := by
  filter_upwards [ha.far_letter h true,ha.far_letter h false] with x hx hy
  cases d <;> simp [exciter,mul_add,add_mul,mul_sub,sub_mul,hx,hy]

theorem Drive.far_odd (ha : Drive d A) (h : Minimizes t K μ ω) (p : P) :
    ∀ᶠ x in cofinite, dot t K μ ω (actP t K μ (odd p) A) (exciter d x) = 0 := by
  let Y := actP t K μ (odd p) A
  have hy : PatchOp Y := ha.patch.act ..
  have he : star Y = -(if d then Y else -Y) := by
    unfold Y
    rw [odd,act_mul,act_X,act_even,heat_adj,onPatch_adj (base_self _ _ _),ha.adj]
    split <;> simp [onPatch]
  filter_upwards [hy.far_exciter h d] with x hx
  have hh := dot_sym h hy (drive d x).patch
  change dot t K μ ω Y _ = 0
  rw [dot,dot,he,(drive d x).adj] at hh
  rw [dot,he]
  cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false,neg_neg,neg_mul,map_neg,hx] at hh ⊢ <;> linarith

theorem Silent.far (hs : Silent t K μ ω A) (h : Minimizes t K μ ω) (ha : Drive d A) :
    Tendsto (fun x => dot t K μ ω A (exciter d x)) cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨p,hp⟩ := (ha.realizes h).odd_near (hs.limit h ha) (show 0 < ε^2/2 by positivity)
  have hv := size_act _ _ _ _ _ (1-odd p) h ha.patch
  have hm : actP t K μ (1-odd p) A = A - actP t K μ (odd p) A := by
    rw [actP,map_sub,map_one]; rfl
  rw [hm] at hv
  filter_upwards [ha.far_odd h p] with x hx
  have hc := dot_cs h (ha.patch.sub (ha.patch.act t K μ (odd p))) (drive d x).patch
  rw [hv,dot_sub,hx,sub_zero,size_exciter h] at hc
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> nlinarith only [hc,hp,he]


end XY.Square.Pulse
