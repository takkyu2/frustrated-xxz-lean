module

public import XXZ.DelayCost

/-!
# Vanishing delayed norm for a local time derivative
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

def duration (n : ℕ) := (n:ℝ)+1
theorem duration_pos (n) : 0 < duration n := by unfold duration; positivity

def delayed (q : Box t K μ) (n : ℕ) (A : Spot) :=
  Upper.kernel q.H (duration n) *ᵥ Selection.act q A 0

def lagMass (s : Series t K μ η) (A : Spot) (p : ℕ × ℕ) :=
  mass (delayed (s.p p.2) p.1 A)

theorem move_pulse (q : Box t K μ) (A : Spot) :
    Selection.act q (heat t K μ A) 0 =
      q.H *ᵥ Selection.act q A 0 - adOp q.delta (A q.L 0) *ᵥ q.v := by
  have hd : heat t K μ A q.L 0 + adOp q.delta (A q.L 0) = adOp q.H (A q.L 0) := by
    change adOp (hamiltonian t K μ q.L) _ + adOp _ _ = _
    rw [Box.delta,sub_ad,add_sub_cancel]
  apply eq_sub_iff_add_eq.mpr
  rw [Selection.act,Selection.act,← add_mulVec,hd,adOp,sub_mulVec,← mulVec_mulVec,
    ← mulVec_mulVec,show q.H *ᵥ q.v = 0 from q.ground,mulVec_zero,sub_zero]

theorem PureField.contract (hp : PureField q) (hr : Zone t K) (n : ℕ) (u : Wave (Site q.L)) :
    mass (Upper.kernel q.H (duration n) *ᵥ u) ≤ mass u := by
  simpa using (hp.flow hr (duration_pos n).le).small u

theorem lag_bound (hp : PureField q) (hr : Zone t K) (n : ℕ) (A : Spot) :
    mass (delayed q n (heat t K μ A)) ≤
    2 * ((1/duration n)^2 * mass (Selection.act q A 0) + ‖adOp q.delta (A q.L 0)‖^2) := by
  rw [delayed,move_pulse,Matrix.mulVec_sub,Matrix.mulVec_mulVec]
  apply (mass_sub_le _ _).trans
  refine mul_le_mul_of_nonneg_left (add_le_add (hp.after (duration_pos n) _) ?_) (by norm_num)
  apply (hp.contract hr n _).trans
  simpa only [q.unit,mul_one] using mass_bound q.v (adOp q.delta (A q.L 0))

theorem lag_heat (hs : ∀ i, PureField (s.p i)) (hr : Zone t K)
    (hw : Minimizes t K μ η) (ha : PatchOp A) :
    Tendsto (lagMass s (heat t K μ A)) iter (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := patch_cost (t := t) (K := K) (μ := μ) ha
  have h1 : Tendsto (fun p : ℕ × ℕ => 1/duration p.1) iter (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp iter_R
  have h2 := (s.mass hw ha (fun _ => 0)).comp iter_i
  have h3 := ((s.small.comp iter_i).const_mul c).pow 2
  have hu := (((h1.pow 2).mul h2).add h3).const_mul 2
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,mul_zero,add_zero] at hu
  apply squeeze_zero (fun _ => mass_nonneg _) _ hu
  intro p
  apply (lag_bound (hs p.2) hr p.1 A).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (pow_le_pow_left₀ (norm_nonneg _) ((h (s.p p.2).L 0).2 _ _) 2)) (by norm_num)

theorem lag_close (hp : PureField q) (hr : Zone t K) (n : ℕ) (A B : Spot) :
    mass (delayed q n A) ≤ 2 * (mass (Selection.act q (A-B) 0) + mass (delayed q n B)) := by
  have he : delayed q n A = delayed q n (A-B) + delayed q n B := by
    simp only [delayed,Selection.act,Pi.sub_apply,sub_mulVec,mulVec_sub,sub_add_cancel]
  rw [he]
  exact (mass_add_le _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hp.contract hr n _) le_rfl) (by norm_num))


end Iso

end XY.Square.Pulse
