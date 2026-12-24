module

public import XXZ.BiWord
public import XXZ.LagPair

/-!
# Stability and boundedness for two words separated by a positive transfer matrix
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper.Generating


open Matrix
open scoped Matrix.Norms.L2Operator

variable {X Y : Type} [Fintype Y] {ψ : Wave Y} {T : Op Y}

def channel (f : X → Y) (ψ : Wave Y) (T : Op Y) : JointTable X :=
  fun u v => ev ψ (wordOp (relabel f u) * T * wordOp (relabel f v))

theorem sweep_ev (f : X → Y) (ψ : Wave Y) (w : Word X) (z : ℂ) (B C : Op Y) :
    gen w z (fun u => ev ψ (B * wordOp (relabel f u) * C)) =
      ev ψ (B * sweep f w z * C) := by
  induction w generalizing B with
  | nil => rfl
  | cons a w ih =>
    have he : signed (f a.1) a.2 = coeff a • ladder (f a.1) a.2 := by
      unfold coeff signed
      cases a.2 <;> simp
    rw [gen,ih]
    have ht (u : Word X) : wordOp (relabel f (a::u)) =
        ladder (f a.1) a.2 * wordOp (relabel f u) := rfl
    simp only [ht,← mul_assoc]
    rw [ih (B * ladder (f a.1) a.2)]
    rw [show sweep f (a::w) z = pulse (signed (f a.1) a.2) z * sweep f w z from rfl,he,pulse]
    simp only [mul_add,add_mul,one_mul,Matrix.mul_smul,Matrix.smul_mul,ev_add,ev_smul,mul_assoc]

theorem split_ev (f : X → Y) (ψ : Wave Y) (T : Op Y) (w v : Word X) (x y : ℂ) :
    splitGen (channel f ψ T) w v x y = ev ψ (sweep f w x * T * sweep f v y) := by
  have he (u : Word X) : gen v y (channel f ψ T u) =
      ev ψ (wordOp (relabel f u) * T * sweep f v y) := by
    unfold channel
    simpa only [mul_one] using sweep_ev f ψ v y (wordOp (relabel f u) * T) 1
  simp_rw [splitGen,he]
  simpa only [one_mul,mul_assoc] using sweep_ev f ψ w x 1 (T*sweep f v y)

theorem channel_spec (f : X → Y) (hp : Law ψ) (hr : Plain ψ) (ht : Flow ψ T) :
    Separate (channel f ψ T) := by
  refine ⟨by simpa [channel,ev_one,hp.unit] using ht.right 1,fun _ _ =>
    (((fixed_word _).mul ht.real).mul (fixed_word _)).real hr,?_⟩
  intro w v x y hx hy
  rw [split_ev]
  have h₁ := hp.bound ((sweep_line f w).right ht.good) 0 hx
  have hu : ev ψ T = 1 := by simpa [ev_one,hp.unit] using ht.right 1
  rw [sweep_zero,one_mul,hu,norm_one] at h₁
  have h₂ := hp.bound ((sweep_line f v).left (((sweep_line f w).good x hx.le).mul ht.good)) 0 hy
  rw [sweep_zero,mul_one] at h₂
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (spread_nonneg _ _ hx))

theorem channel_bound (f : X → Y) (hp : Law ψ) (ht : Flow ψ T) (w v : Word X) :
    ‖channel f ψ T w v‖ ≤ 1 := by
  have he (w : Word Y) : Small (wordOp w) 1 := by
    intro u
    have hh := Pulse.mass_bound u (wordOp w)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (Pulse.word_norm w) _) (mass_nonneg _))
  simpa [channel] using (((he (relabel f w)).mul ht.small).mul (he (relabel f v))).ev_le hp.unit

theorem channel_single (f : X → Y) (hp : Law ψ) (hr : Plain ψ) (ht : Flow ψ T)
    (a b : X × Bool) :
    ‖channel f ψ T [a] [] * channel f ψ T [] [b] - channel f ψ T [a] [b]‖ ≤
      corrY ψ T (f a.1) (f b.1) := by
  have he (i : Y) (d : Bool) : signed i d =
      (if d then (-1:ℂ) else 1) • ladder i d := by cases d <;> simp [signed]
  have hl := cov_le hp hr ht (f a.1) (f b.1) a.2 b.2
  rw [he,he,cov_smul,norm_mul,norm_mul] at hl
  have hu (d : Bool) : ‖if d then (-1:ℂ) else 1‖ = 1 := by split <;> simp
  simp only [hu,one_mul] at hl
  cases a; cases b
  simp only [channel,relabel_nil,relabel_cons,wordOp_nil,wordOp_cons,mul_one,one_mul,
    ht.left,ht.right]
  exact hl

end XY.Square.Upper.Generating
