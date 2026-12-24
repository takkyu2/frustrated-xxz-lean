module

public import XXZ.Indicators
public import XXZ.BeamRuns

/-!
# Summing polynomial errors before taking the response limit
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

open Polynomial
variable {ι : Type} [Fintype ι] {w : Observer} {G : BulkOp} {p q : Spectral.P}
  {r R ε : ℝ} {g : (L : ℕ) → Site L → ι}

theorem response_sum {k : ι → Form} {L : Form}
    (hv : 0 < r) (ha : Admissible a R L)
    (hb : ∀ i, Admissible a R (k i)) (hf : Accurate a R r (ε*r) p)
    (he : ∑ i, k i (p*(1+remainder r p)) = L (p*(1+remainder r p)))
    (hh : ∑ i, k i (remainder r p^2) = L (remainder r p^2)) :
    |(∑ i, response (k i) r) - response L r| ≤ ε := by
  have hl := sum_le_sum (s := univ) fun i _ => (hb i).pos.lower hv p
  have hu := sum_le_sum (s := univ) fun i _ => (hb i).pos.upper hv p
  have hx := hf.bounds hv ha
  rw [mul_div_cancel_right₀ _ hv.ne'] at hx
  simp_rw [← value_remainder] at he
  rw [sum_add_distrib,← sum_div,hh,he] at hu
  rw [he] at hl
  have hk := div_le_div_of_nonneg_right (hf L ha).1 hv.le
  rw [mul_div_cancel_right₀ _ hv.ne'] at hk
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hx.1,hx.2,hk]

theorem channels (ha : PatchOp A) (t K μ : ℝ) (hv : 0 < r) (he : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (g : (L : ℕ) → Site L → ι),
      ∀ w, Passive (base t K μ) w →
        |(∑ i, response (lines (base t K μ) w (spread (channel g i) A)) r)
        - response (patchLines (base t K μ) w A) r| ≤ ε := by
  obtain ⟨M,R,hm,hr,hc⟩ := sign_class (base_local t K μ) ha
  obtain ⟨p,hf⟩ := accurate hm hr hv (mul_pos he hv)
  obtain ⟨ι,hi,g,hp,hh⟩ := split_two ha t K μ (p*(1+remainder r p)) (remainder r p^2)
  exact ⟨ι,hi,g,fun w hw => response_sum hv (patch_class ha hw hc)
    (fun i => hc w hw _ (channel_small g i)) hf (hp w) (hh w)⟩

theorem combine (g : (L : ℕ) → Site L → ι) (A : Spot) (u : ι → ℝ) :
    (∑ i, u i • spread (channel g i) A) = spread (fun L x => u (g L x)) A := by
  funext L
  simp only [Finset.sum_apply,Pi.smul_apply,spread_real,smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [channel,ite_smul,smul_ite]

theorem sine_mask {T : ι → Tone} (hx : ∀ i, (T i).X = 0)
    (hy : ∀ i, (T i).Y = spread (channel g i) A) : Masked A T := by
  intro u
  refine ⟨fun L x => Real.sin ((T (g L x)).v*u),
    fun L x => Real.abs_sin_le_one _,?_⟩
  simp only [force,Tone.drive_eq,hx,hy,smul_zero,zero_add]
  exact combine _ _ _

end Iso

end XY.Square.Pulse
