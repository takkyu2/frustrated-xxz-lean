module

public import XXZ.Components

/-!
# Arbitrary simultaneous tests on finite families of bonds and sites
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Matrix
variable {X E I O : Type} [Fintype X] [Fintype E] [Fintype I] [Fintype O]
  {ω : State} {t K : ℝ} {f : X ↪ Cell} {G : Graph X E}

def response (q : Bool) (G : Graph X E) (f : X ↪ Cell) (t K : ℝ) (u : E → ℝ) :=
  ∑ e, ((weight q t K*u e:ℝ):ℂ) • (spin q f (G.site e) - spin q f (G.tip e))

def vertical (q : Bool) (G : Graph X E) (f : X ↪ Cell) (u : E → ℝ) (e : E) :=
  if q then stagger (f (G.site e)) * u e else 0
def horizontal (q : Bool) (u : E → ℝ) (e : E) := if q then 0 else u e

theorem response_eq (q : Bool) (hg : G.Lattice f) (u : E → ℝ) (t K : ℝ) :
    probe G t K (horizontal q u) (vertical q G f u) = response q G f t K u := by
  apply Finset.sum_congr rfl
  intro e _
  cases q
  · simp [horizontal,vertical,weight,spin]
  · simp only [horizontal,vertical,weight,spin,ite_true,mul_zero,Complex.ofReal_zero,zero_smul,
      zero_add,hg e,stagger_add,stagger_step]
    push_cast
    module

omit [Fintype X] in
theorem bill_eq (q : Bool) (G : Graph X E) (f : X ↪ Cell) (u : E → ℝ) (t K : ℝ) :
    bill t K (horizontal q u) (vertical q G f u) =
      weight q t K / 2 * ∑ e, (u e)^2 := by
  rw [bill,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  cases q
  · simp [horizontal,vertical,weight]
  · simp only [horizontal,vertical,weight,ite_true,mul_pow,sq (stagger _),stagger_unit]
    ring

theorem response_adj (q : Bool) (G : Graph X E) (f : X ↪ Cell) (t K : ℝ) (u : E → ℝ) :
    (response q G f t K u)ᴴ = response q G f t K u := by
  simp only [response,conjTranspose_sum,conjTranspose_smul,conjTranspose_sub,spin_adj,
    Complex.star_def,Complex.conj_ofReal]

theorem observe {A B H : Op X} {d : ℝ} (ht : TI ω)
    (ha : Aᴴ = A) (hb : Bᴴ = B) (hv : 0 ≤ readout ω f (variation H B A d)) :
    4 * readout ω f (B*A) ≤ readout ω f (osc B H) + 2*d := by
  have hm := (ht.1.valid.rep f).adj (B*A)
  rw [conjTranspose_mul,ha,hb] at hm
  have h1 := readout_one ht f
  rw [variation,osc_eq hb,hb,readout,moment_sub,moment_add,moment_smul,moment_smul,
    moment_add,hm,Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul,
    two_mul (moment _ _ + _),Complex.add_re,Complex.add_re,Complex.conj_re] at hv
  unfold readout at h1 ⊢
  rw [h1] at hv
  linarith

theorem graph_response [Nonempty X] (q : Bool) (hg : G.Lattice f) (ht : 0 ≤ t)
    (hk : 0 ≤ K) (hw : Minimizes t K (2*K) ω) {v : I ↪ X} (hv : G.Interior v)
    (u : I → ℝ) (w : E → ℝ) :
    4 * readout ω f (mode (spin q f) (spread v u) * response q G f t K w) ≤
      strength q t K * (∑ i, (u i)^2) + weight q t K * (∑ e, (w e)^2) := by
  have he := energy_test ht hk hw hg hv (mode (spin q (v.trans f)) u)
    (horizontal q w) (vertical q G f w)
  rw [response_eq q hg,bill_eq,extend_mode _ _ _ _ (extend_spin _ _ _)] at he
  have ho := observe hw.1 (response_adj ..) (mode_adj (spin_adj q f) _) he
  have hh := graph_budget q hg hw.1 ht hk (spread v u)
  rw [spread_square] at hh
  linarith

end XY.Square.Instrument
