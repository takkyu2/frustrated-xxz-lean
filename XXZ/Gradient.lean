module

public import XXZ.Signals

/-!
# A bounded discrete gradient for each static correlation kernel
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Matrix
variable {X E I O : Type} [Fintype X] [Fintype E] [Fintype I] [Fintype O]
  {ω : State} {t K : ℝ} {f : X ↪ Cell} {G : Graph X E}

def edgeSum (k : Cell → ℝ) (a : Bool) (i : I ↪ Cell) (j : O ↪ Cell)
    (u : I → ℝ) (w : O → ℝ) :=
  ∑ x, ∑ y, u x*w y*(k (j y - i x) - k (j y + step a - i x))

theorem response_spread (q : Bool) (G : Graph X E) (f : X ↪ Cell) (t K : ℝ)
    (p : O ↪ E) (w : O → ℝ) :
    response q G f t K (spread p w) = ∑ y, ((weight q t K*w y:ℝ):ℂ) •
      (spin q f (G.site (p y)) - spin q f (G.tip (p y))) :=
  spread_sum p w (fun e r => ((weight q t K*r : ℝ):ℂ) •
    (spin q f (G.site e) - spin q f (G.tip e))) (by simp)

theorem correlate (q : Bool) (hg : G.Lattice f) (h : TI ω) (t K : ℝ)
    (i : I ↪ Cell) (j : O ↪ Cell) (u : I → ℝ) (w : O → ℝ)
    (a : Bool) (v : I ↪ X) (p : O ↪ E)
    (hi : ∀ x, f (v x) = i x) (hj : ∀ y, f (G.site (p y)) = j y)
    (ha : ∀ y, G.axis (p y) = a) :
    readout ω f (mode (spin q f) (spread v u) * response q G f t K (spread p w)) =
      weight q t K * edgeSum (kernel q ω) a i j u w := by
  rw [mode_spread,response_spread]
  simp only [readout,Finset.sum_mul,Finset.mul_sum,moment_sum,Complex.re_sum,edgeSum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,moment_smul,moment_sub,
    Complex.re_ofReal_mul,Complex.sub_re]
  have hh (b c : X) : (moment (pull f ω) (spin q f b * spin q f c)).re =
      kernel q ω (f c - f b) := spin_kernel q h f b c
  rw [hh,hh,hg,hj,hi,ha]
  ring

theorem bilinear (q : Bool) (ht : 0 ≤ t) (hk : 0 ≤ K) (hw : Minimizes t K (2*K) ω)
    (a : Bool) (i : I ↪ Cell) (j : O ↪ Cell) (u : I → ℝ) (w : O → ℝ) :
    4*weight q t K * edgeSum (kernel q ω) a i j u w ≤
      strength q t K * (∑ x, (u x)^2) + weight q t K * (∑ y, (w y)^2) := by
  obtain ⟨s,hs,v,p,hv,hi,hj,ha⟩ := region i j a
  have : Nonempty s := hs.to_subtype
  have he := graph_response q (grid_lattice s) ht hk hw hv u (spread p w)
  rw [correlate q (grid_lattice s) hw.1 t K i j u w a v p hi hj ha,spread_square,
    ← mul_assoc] at he
  exact he

def Bound (k : Cell → ℝ) (D : ℝ) : Prop :=
  ∀ {I O : Type} [Fintype I] [Fintype O] (a : Bool) (i : I ↪ Cell) (j : O ↪ Cell)
    (u : I → ℝ) (w : O → ℝ),
    (edgeSum k a i j u w)^2 ≤ D * (∑ x, (u x)^2) * (∑ y, (w y)^2)

theorem bound (q : Bool) (ht : 0 ≤ t) (hk : 0 ≤ K) (hw : Minimizes t K (2*K) ω)
    (hp : 0 < weight q t K) :
    Bound (kernel q ω) (strength q t K / (4*weight q t K)) := by
  intro A B _ _ a i j u w
  let s := edgeSum (kernel q ω) a i j u w
  let y := ∑ x, (w x)^2
  have hy : 0 ≤ y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change s^2 ≤ _ * y
  by_cases hz : y = 0
  · have he (x) : w x = 0 := by
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg (w z))).mp hz x
        (Finset.mem_univ _)
      exact eq_zero_of_pow_eq_zero hh
    simp [s,edgeSum,he,hz]
  have he := bilinear q ht hk hw a i j (fun x => y*u x) (fun z => (2*s)*w z)
  have h1 : edgeSum (kernel q ω) a i j (fun x => y*u x) (fun z => 2*s*w z) = y*(2*s)*s := by
    conv_rhs => rhs; unfold s
    simp only [edgeSum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1] at he
  simp only [mul_pow,← Finset.mul_sum] at he
  change _ ≤ _ + _ * (_ * y) at he
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hy (Ne.symm hz))
  field_simp
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hy (Ne.symm hz))
  linarith

end XY.Square.Instrument
