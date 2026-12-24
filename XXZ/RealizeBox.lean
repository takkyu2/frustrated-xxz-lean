module

public import XXZ.OscComm

/-!
# Realizing masses, overlaps and excitation energies in growing boxes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}


theorem Box.word (q : Box t K μ) (u : Word Cell) (x : Site q.L) :
    ev q.v (atWord u q.L x) = q.state u := by
  have hs := move_moment (Equiv.addLeft x) q.v (relabel (project q.L) u)
  rw [relabel_comp, show move (Equiv.addLeft x) q.v = q.v from q.uniform x] at hs
  exact hs

theorem Series.evaluate (a : Series t K μ η) (hw : Minimizes t K μ η)
    (ha : PatchOp A) (x : ∀ i, Site (a.p i).L) :
    Tendsto (fun i => (ev (a.p i).v (A (a.p i).L (x i))).re) atTop (𝓝 (measureAt t K μ η A)) := by
  suffices ∀ z : ℂ, Tendsto (fun i => (z * ev (a.p i).v (A (a.p i).L (x i))).re)
      atTop (𝓝 (sensor t K μ η (z • Pulse.orbit A))) by
    have hh := this 1
    simp only [one_mul,one_smul] at hh
    exact hh
  induction ha with
  | atom u =>
    intro z
    rw [orbit_atWord,(sensor_spec hw).2 z u]
    simp only [Box.word]
    exact Complex.continuous_re.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp a.tends u).const_mul z)
  | plus _ _ ha hb =>
    intro z
    simp only [Pi.add_apply,ev_add,mul_add,Complex.add_re,map_add,smul_add]
    exact (ha z).add (hb z)
  | scale _ z ha =>
    intro r
    simpa only [Pi.smul_apply,ev_smul,map_smul,smul_smul,mul_assoc] using ha (r*z)

def act (q : Box t K μ) (A : Spot) (x : Site q.L) := A q.L x *ᵥ q.v

theorem Series.overlap (a : Series t K μ η) (hw : Minimizes t K μ η)
    (ha : PatchOp A) (hb : PatchOp B) (x : ∀ i, Site (a.p i).L) :
    Tendsto (fun i => (br (act (a.p i) A (x i)) (act (a.p i) B (x i))).re)
      atTop (𝓝 (dot t K μ η A B)) := by
  simp only [act,br_mul]
  exact a.evaluate hw (ha.adj.times hb) x

theorem Series.mass (a : Series t K μ η) (hw : Minimizes t K μ η)
    (ha : PatchOp A) (x : ∀ i, Site (a.p i).L) :
    Tendsto (fun i => XY.mass (act (a.p i) A (x i))) atTop (𝓝 (Pulse.size t K μ η A)) := by
  simpa only [br_self,Complex.ofReal_re,Pulse.size] using a.overlap hw ha ha x

theorem Box.charge (q : Box t K μ) (A : Spot) (x : Site q.L) :
    (ev (act q A x) q.H).re - (br (act q A x) (act q (heat t K μ A) x)).re =
      val q.v ((A q.L x)ᴴ * adOp q.delta (A q.L x)) := by
  have hh : q.H *ᵥ (A q.L x *ᵥ q.v) =
      (heat t K μ A q.L x + adOp q.delta (A q.L x)) *ᵥ q.v := by
    have hd : heat t K μ A q.L x + adOp q.delta (A q.L x) = adOp q.H (A q.L x) := by
      change adOp (hamiltonian t K μ q.L) _ + adOp _ _ = _
      rw [Box.delta,sub_ad,add_sub_cancel]
    rw [hd,adOp,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      show q.H *ᵥ q.v = 0 from q.ground,mulVec_zero,sub_zero]
  unfold act
  rw [← br_ev,hh,add_mulVec,br_add,Complex.add_re,add_sub_cancel_left,br_mul]
  rfl

theorem Series.charge (a : Series t K μ η) (hw : Minimizes t K μ η)
    (ha : PatchOp A) (x : ∀ i, Site (a.p i).L) :
    Tendsto (fun i => (ev (act (a.p i) A (x i)) (a.p i).H).re)
      atTop (𝓝 (fare t K μ η A)) := by
  obtain ⟨c,hc,h⟩ := patch_cost (t := t) (K := K) (μ := μ) ha
  have hz : Tendsto (fun i => val (a.p i).v
      ((A (a.p i).L (x i))ᴴ * adOp (a.p i).delta (A (a.p i).L (x i)))) atTop (𝓝 0) := by
    have hd := (a.small.const_mul c).const_mul c
    rw [mul_zero,mul_zero] at hd
    apply squeeze_zero_norm _ hd
    intro i
    obtain ⟨hn,hk⟩ := h (a.p i).L (x i)
    let D := (A (a.p i).L (x i))ᴴ * adOp (a.p i).delta (A (a.p i).L (x i))
    have hl : ‖D‖ ≤ c * (c * (a.p i).ε) := (norm_mul_le _ _).trans
      (mul_le_mul (by rwa [l2_opNorm_conjTranspose]) (hk _ _) (norm_nonneg _) hc)
    have hu := val_norm (a.p i).v D
    have hv := val_norm (a.p i).v (-D)
    rw [(a.p i).unit,mul_one] at hu
    rw [(a.p i).unit,mul_one,norm_neg,Pulse.val,ev_neg,Complex.neg_re] at hv
    rw [Real.norm_eq_abs]
    exact (abs_le.mpr ⟨neg_le.mp hv,hu⟩).trans hl
  have hs := hz.add (a.overlap hw ha (ha.heat t K μ) x)
  rw [zero_add] at hs
  exact hs.congr (fun i => (sub_eq_iff_eq_add.mp ((a.p i).charge A (x i))).symm)


end XY.Square.Selection
