module

public import XXZ.StationaryPart
public import XXZ.Signals

/-!
# Static susceptibility to one transverse bond difference at half filling
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B C : Spot} {G : BulkOp}

open XY.Square.Dynamic Switch Instrument

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] {f : X ↪ Cell} {u : Y ↪ X}
  {P Q : Op X}

variable {J : Instrument.Graph X E}

theorem gain_from_variation (h : TI ω) {B Z H : Op X} {d : ℝ}
    (hz : Zᴴ = Z) (he : 0 ≤ readout ω f (Instrument.variation H B Z d)) :
    4 * readout ω f (Bᴴ*Z) ≤ readout ω f (dissipate H B 0) + 2*d := by
  have ha := (h.1.valid.rep f).adj (Bᴴ*Z)
  rw [conjTranspose_mul,conjTranspose_conjTranspose,hz] at ha
  have hh := readout_one h f
  rw [Instrument.variation,readout,moment_sub,moment_add,moment_smul,moment_smul,moment_add,
    ha,Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul,two_mul (moment _ _ + _),
    Complex.add_re,Complex.add_re,Complex.conj_re] at he
  unfold readout at hh ⊢
  rw [hh] at he
  linarith

theorem single_probe (G : Instrument.Graph X E) (e : E) (t K r : ℝ) :
    ∃ a b : E → ℝ, probe G t K a b =
        ((2*t*r:ℝ):ℂ) • (spinX (G.site e) - spinX (G.tip e)) ∧ bill t K a b = t*r^2 := by
  refine ⟨fun i => if i = e then r else 0,fun _ => 0,?_,?_⟩
  · rw [Instrument.probe,sum_eq_single e] <;> simp_all
  rw [bill,sum_eq_single e] <;> simp_all

theorem x_copy (f : X ↪ Cell) (x : X) :
    Copies f (spinX x) ((1/2:ℝ) • exciter true (f x)) := by
  intro L i g hg
  rw [extend_x,hg]
  simp only [spinX,exciter,ite_true,letter,Pi.smul_apply,Pi.add_apply,Complex.coe_smul,add_comm]

theorem edge_copy (f : X ↪ Cell) (x y : X) (t r : ℝ) :
    Copies f (((2*t*r:ℝ):ℂ) • (spinX x - spinX y))
      ((t*r) • (exciter true (f x) - exciter true (f y))) := by
  have hh := ((x_copy f x).sub (x_copy f y)).scale ((2*t*r:ℝ):ℂ)
  rw [Complex.coe_smul (E := Spot),← smul_sub,smul_smul,show 2*t*r*(1/2:ℝ) = t*r by ring] at hh
  exact hh

theorem single_inequality [Nonempty X] (ht : 0 ≤ t) (hk : 0 ≤ K)
    (h : Minimizes t K (2*K) ω) (hg : J.Lattice f) (hv : J.Interior u) (e : E)
    {D : Op Y} (hp : Copies f (extendOp u D) A) (ha : PatchOp A) (r : ℝ) :
    2*(t*r)*dot t K (2*K) ω A (exciter true (f (J.site e)) - exciter true (f (J.tip e))) ≤
      fare t K (2*K) ω A + t*r^2 := by
  obtain ⟨a,b,he,hd⟩ := single_probe J e t K r
  have hh := energy_test ht hk h hg hv D a b
  rw [he,hd] at hh
  have hz := gain_from_variation h.1
    (by rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,conjTranspose_sub,Instrument.x_adj,Instrument.x_adj])
    hh
  have hx := ((drive true (f (J.site e))).sub (drive true (f (J.tip e)))).patch
  rw [hp.dissipation hg hv h ha,
    ← (hp.adj.mul (edge_copy _ _ _ _ _)).read (ha.adj.times (hx.real _)) h] at hz
  unfold fare dot
  rw [mul_smul_comm,map_smul,smul_eq_mul] at hz
  linarith

theorem gradient_chi (ht : 0 < t) (hk : 0 ≤ K) (h : Minimizes t K (2*K) ω)
    (x : Cell) (a : Bool) (ha : PatchOp A) :
    (dot t K (2*K) ω A (exciter true x - exciter true (x + step a)))^2 ≤
      fare t K (2*K) ω A / t := by
  obtain ⟨s,hs⟩ := ha.copies
  obtain ⟨P,hP⟩ := hs s (Subset.refl _)
  let j : Unit ↪ Cell := ⟨fun _ => x,fun i j _ => Subsingleton.elim i j⟩
  obtain ⟨r,hr,v,p,hv,he,hj,hb⟩ := region (inPatch s) j a
  have : Nonempty r := hr.to_subtype
  have hg := grid_lattice r
  have hx : inPatch r ((Instrument.grid r).site (p ())) = x := hj ()
  let b := dot t K (2*K) ω A (exciter true x - exciter true (x + step a))
  have hu := single_inequality ht.le hk h hg hv (p ())
    (hP.push (f := inPatch r) (u := v) he) ha b
  rw [hg (p ()),hx,hb] at hu
  rw [le_div_iff₀ ht]
  unfold b at hu
  linarith

end XY.Square.Pulse
