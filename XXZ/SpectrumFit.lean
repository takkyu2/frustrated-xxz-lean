module

public import XXZ.SpectrumCap

/-!
# Two polynomial witnesses against an infrared charge
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

theorem infrared {f : Cell → ℝ} (h : Earned j f A B D) (hj : 1 ≤ j) (hr : 0 < r)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ∀ n, fee j n ≤ a) (hg : ∀ n, fee (j+1) n ≤ b) :
    D - ((r^2+A)*a + B*b)/(4*r) ≤ Gram.weight f := by
  apply Gram.weight_bound
  intro F hF
  obtain ⟨C,hc,hw⟩ := window_control hF
  have hh (n : ℕ) :
      4*r*(D - Gram.square f F - C/((n:ℝ)+1)*f 0) ≤ (r^2+A)*a + B*b := by
    exact (fixed h hj hr n hc hw).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hf n) (by positivity)) (mul_le_mul_of_nonneg_left (hg n) hb))
  have hd : Tendsto (fun n : ℕ => C/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  have he := le_of_tendsto ((tendsto_const_nhds (x:=D - Gram.square f F) |>.sub
    (hd.mul_const (f 0))).const_mul (4*r)) (Eventually.of_forall hh)
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  linarith

structure Trial where
  penalty : ℝ
  α : ℝ
  u : ℝ
  c : ℝ
  y : ℝ → ℝ
  m : ℝ
  n : ℝ

def loadOf (q b : Bool) (j : ℕ) (x : ℝ) := if q = b then max 0 x ^ j else 0

structure Fits (P : Trial) (q b : Bool) (j : ℕ) : Prop where
  pos : 0 < P.penalty
  bound : ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
    P.y x ^ 2 ≤ P.penalty * (P.α - P.u*x - P.c*x^2 + loadOf q b j x)
  zeroth : Tendsto (fun L => avg L P.y) atTop (𝓝 P.m)
  first : Tendsto (fun L => avg L (fun x => P.y x*x)) atTop (𝓝 P.n)

def loadSum (q b : Bool) (j L : ℕ) (S : Site L → ℝ) :=
  (∑ p, loadOf q b j (gamma p) * S p) / volume L

theorem two_sums (b : Bool) (j : ℕ) (ψ : Wave (Site L)) :
    loadSum false b j L (structureFactor false ψ) + loadSum true b j L (structureFactor true ψ)
      = part j L (structureFactor b ψ) := by
  cases b <;> simp [loadSum,loadOf,part]

def bond (q : Bool) (ω : State) := if q then Cz ω else Cx ω
def base (q : Bool) (d : ℝ) (ω : State) :=
  if q then 2*Cx ω else Cx ω + d*Cz ω
def tilt (q : Bool) (d : ℝ) (ω : State) :=
  if q then 2*Cx ω else Cz ω + d*Cx ω

theorem offset_eq (hd : K = 2*t*d) (q : Bool) (ω : State) :
    offset q t K ω = 2*t * base q d ω := by
  cases q <;> simp [offset,base,hd] <;> ring

theorem slope_eq (hd : K = 2*t*d) (q : Bool) (ω : State) :
    slope q t K ω = 2*t * tilt q d ω := by
  cases q <;> simp [slope,tilt,hd] <;> ring

def merit (P : Trial) (q : Bool) (d : ℝ) (ω : State) (u v : ℝ) :=
  4*(base q d ω*u + tilt q d ω*v) - P.penalty * rate q d ω
    + P.u * bond q ω + P.c * double (kernel q ω) - P.α/4

theorem merit_cont (P : Trial) (q : Bool) (d : ℝ) :
    Continuous (fun v : State × ℝ × ℝ => merit P q d v.1 v.2.1 v.2.2) := by
  have hc := (double_cont.comp (kernel_cont q)).comp (continuous_fst (Y:=ℝ × ℝ))
  have he := (rate_cont q d).comp (continuous_fst (Y:=ℝ × ℝ))
  unfold Function.comp at hc he
  unfold merit base tilt bond
  cases q <;> simp only [ite_true,Bool.false_eq_true,ite_false,Cx,Cz,G,corr,checker,checkerCorr,
    joint] at * <;> fun_prop

end XY.Square.Momentum.Spectrum
