module

public import XXZ.Copies
public import XXZ.NoAtom

/-!
# Stationarity and the local positive energy form on all word patches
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

def heat (t K μ : ℝ) := localD (hamiltonian t K μ)

theorem heat_eq (t K μ : ℝ) : heat t K μ = -localD (base t K μ) := by
  apply LinearMap.ext
  intro A
  funext L i
  simp [heat,localD_eq,onSites,base,sub_eq_add_neg,add_comm]

theorem PatchOp.heat (h : PatchOp A) (t K μ : ℝ) : PatchOp (heat t K μ A) := by
  rw [heat_eq,LinearMap.neg_apply]
  exact (h.der _ _ _).neg

theorem heat_adj (A : Spot) (t K μ : ℝ) :
    star (heat t K μ A) = -heat t K μ (star A) :=
  d_star (funext fun L => (hamiltonian_hermitian t K μ L).eq) _

theorem stationary (h : Minimizes t K μ ω) (ha : PatchOp A) :
    measureAt t K μ ω (heat t K μ A) = 0 := by
  rw [heat_eq,LinearMap.neg_apply,map_neg]
  exact neg_eq_zero.mpr ((sensor_spec h).1.still ha)

theorem patch_sym (h : Minimizes t K μ ω) (ha : PatchOp A) :
    measureAt t K μ ω (star A) = measureAt t K μ ω A := by
  obtain ⟨s,hs⟩ := ha.copies
  obtain ⟨P,hP⟩ := hs s (Subset.refl _)
  rw [hP.adj.read ha.adj h,hP.read ha h,readout,readout,(h.1.1.valid.rep _).adj,Complex.conj_re]

theorem patch_positive (h : Minimizes t K μ ω) (ha : PatchOp A) :
    0 ≤ measureAt t K μ ω (star A * A) := by
  obtain ⟨s,hs⟩ := ha.copies
  obtain ⟨P,hP⟩ := hs s (Subset.refl _)
  rw [(hP.adj.mul hP).read (ha.adj.times ha) h]
  exact (h.1.1.valid.rep _).square _

theorem patch_unit (h : Minimizes t K μ ω) : measureAt t K μ ω 1 = 1 := by
  rw [(Copies.one (inPatch (∅ : Finset Cell))).read PatchOp.one h]
  exact readout_one h.1 _

variable {J : Instrument.Graph X E} {R : Op Y}

theorem simplify_ad {α : Type} [AddCommGroup α] {D E F X Y : α}
    (h : D+X-F=E+X-Y) : D-E=F-Y := by
  rw [← sub_eq_zero,show D-E-(F-Y) = D+X-F-(E+X-Y) by abel,h,sub_self]

theorem Copies.energy (h : Copies f (extendOp u R) A) (hg : J.Lattice f) (hv : J.Interior u)
    (t K μ : ℝ) :
    Copies f (adOp (localH J t K μ) (extendOp u R)) (heat t K μ A) := by
  intro L i g he
  have hp : J.Periodic g := by
    intro e
    rw [he,he,shiftMap,shiftMap,hg e,project_add,add_assoc]
  have hc := (Instrument.split J _ g hv hp t K μ R).eq
  rw [Instrument.surplus,sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one] at hc
  change hamiltonian t K μ L * A L i - A L i * hamiltonian t K μ L = _
  rw [h L i g he,adOp,extend_sub,extend_mul,extend_mul]
  exact simplify_ad hc

theorem Copies.dissipation (h : Copies f (extendOp u R) A) (hg : J.Lattice f)
    (hv : J.Interior u) (hw : Minimizes t K μ ω) (ha : PatchOp A) :
    readout ω f (dissipate (localH J t K μ) (extendOp u R) 0) =
      2 * measureAt t K μ ω (star A * heat t K μ A) := by
  let H := localH J t K μ
  let B := extendOp u R
  have he : dissipate H B 0 = Bᴴ * adOp H B + Bᴴ * adOp H B - adOp H (Bᴴ*B) := by
    unfold dissipate adOp; noncomm_ring
  have hh := h.adj.mul (h.energy hg hv t K μ)
  have hk : Copies f (extendOp u (Rᴴ*R)) (star A * A) := by
    rw [extend_mul,extend_adj]
    exact h.adj.mul h
  have hs := hk.energy hg hv t K μ
  rw [extend_mul u,extend_adj] at hs
  have hb := ha.adj.times (ha.heat t K μ)
  rw [he,← ((hh.add hh).sub hs).read ((hb.plus hb).sub ((ha.adj.times ha).heat _ _ _)) hw,
    map_sub,map_add,stationary hw (ha.adj.times ha),sub_zero,two_mul]

theorem patch_energy (h : Minimizes t K μ ω) (ha : PatchOp A) :
    0 ≤ measureAt t K μ ω (star A * heat t K μ A) := by
  obtain ⟨s,hs⟩ := ha.copies
  obtain ⟨P,hP⟩ := hs s (Subset.refl _)
  obtain ⟨r,hr,v,_,hv,he,_⟩ := region (inPatch s) (inPatch s) false
  have : Nonempty r := hr.to_subtype
  have hu := zero_test h (grid_lattice r) hv P
  rw [(hP.push (f := inPatch r) (u := v) he).dissipation (grid_lattice r) hv h ha] at hu
  linarith

end XY.Square.Pulse
