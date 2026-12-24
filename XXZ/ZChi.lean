module

public import XXZ.CellVariance
public import XXZ.Signals

/-!
# Suppression of staggered number gradients by Gaussian domination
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

def fluct (i : Cell) : Spot := occ i - (1/2 : ℝ) • (1 : Spot)
def chess (i : Cell) : Spot := stagger i • fluct i

theorem fluct_patch (i : Cell) : PatchOp (fluct i) :=
  (occ_drive i).patch.sub (PatchOp.one.real _)

theorem chess_patch (i : Cell) : PatchOp (chess i) := (fluct_patch i).real _

theorem z_probe (G : Instrument.Graph X E) (e : E) (t K r : ℝ) :
    ∃ a b : E → ℝ, probe G t K a b =
        ((K*r:ℝ):ℂ) • (spinZ (G.site e) + spinZ (G.tip e)) ∧ bill t K a b = K/2*r^2 := by
  refine ⟨fun _ => 0,fun i => if i = e then r else 0,?_,?_⟩
  · rw [Instrument.probe,sum_eq_single e] <;> simp_all
  rw [bill,sum_eq_single e] <;> simp_all

theorem z_copy (f : X ↪ Cell) (x : X) : Copies f (spinZ x) (fluct (f x)) := by
  intro L i g hg
  rw [extend_z,hg]
  simp only [spinZ,fluct,occ,letter,hop,Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,
    Pi.one_apply,Complex.coe_smul]

theorem z_edge_copy (f : X ↪ Cell) (x y : X) (K r : ℝ) :
    Copies f (((K*r:ℝ):ℂ) • (spinZ x + spinZ y))
      ((K*r) • (fluct (f x) + fluct (f y))) := by
  have hh := ((z_copy f x).add (z_copy f y)).scale ((K*r:ℝ):ℂ)
  rwa [Complex.coe_smul (E := Spot)] at hh

theorem z_inequality [Nonempty X] (ht : 0 ≤ t) (hk : 0 ≤ K)
    (h : Minimizes t K (2*K) ω) (hg : J.Lattice f) (hv : J.Interior u) (e : E)
    {D : Op Y} (hp : Copies f (extendOp u D) A) (ha : PatchOp A) (r : ℝ) :
    2*(K*r)*dot t K (2*K) ω A (fluct (f (J.site e)) + fluct (f (J.tip e))) ≤
      fare t K (2*K) ω A + K/2*r^2 := by
  obtain ⟨a,b,he,hd⟩ := z_probe J e t K r
  have hh := energy_test ht hk h hg hv D a b
  rw [he,hd] at hh
  have hz := gain_from_variation h.1
    (by rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,conjTranspose_add,spin_adjoint,spin_adjoint])
    hh
  have hx := (fluct_patch (f (J.site e))).plus (fluct_patch (f (J.tip e)))
  rw [hp.dissipation hg hv h ha,
    ← (hp.adj.mul (z_edge_copy _ _ _ _ _)).read (ha.adj.times (hx.real _)) h] at hz
  unfold fare dot
  rw [mul_smul_comm,map_smul,smul_eq_mul] at hz
  linarith

theorem z_chi (ht : 0 ≤ t) (hk : 0 < K) (h : Minimizes t K (2*K) ω)
    (x : Cell) (a : Bool) (ha : PatchOp A) :
    (dot t K (2*K) ω A (fluct x + fluct (x + step a)))^2 ≤
      fare t K (2*K) ω A / K := by
  obtain ⟨s,hs⟩ := ha.copies
  obtain ⟨P,hP⟩ := hs s (Subset.refl _)
  let j : Unit ↪ Cell := ⟨fun _ => x,fun i j _ => Subsingleton.elim i j⟩
  obtain ⟨r,hr,v,p,hv,he,hj,hb⟩ := region (inPatch s) j a
  have : Nonempty r := hr.to_subtype
  have hg := grid_lattice r
  have hx : inPatch r ((Instrument.grid r).site (p ())) = x := hj ()
  let b := dot t K (2*K) ω A (fluct x + fluct (x + step a))
  have hu := z_inequality ht hk.le h hg hv (p ())
    (hP.push (f := inPatch r) (u := v) he) ha b
  rw [hg (p ()),hx,hb] at hu
  rw [le_div_iff₀ hk]
  unfold b at hu
  nlinarith [mul_nonneg hk.le (sq_nonneg (dot t K (2*K) ω A (fluct x + fluct (x+step a))))]

end XY.Square.Pulse
