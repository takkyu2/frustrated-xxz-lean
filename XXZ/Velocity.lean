module

public import XXZ.Drift

/-!
# Uniform bound for the first-order change of the instantaneous Rayleigh quotient
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X} {a b : ℝ} {d e : ℕ}


variable {ι : Type} {v : Scale ι} {U V : v.Family} {n m : ℕ}


theorem Tight.shifted (ha : Tight v 1 U) (hb : Tight v 2 V) :
    Soft v 3 (fun i => V i - exp (U i) * V i * exp (-(U i))) := by
  have hh := ha.conjugate (hb.relax (by decide))
  have hc := (ha.ad (ha.ad hb)).relax (by decide : 3 ≤ 1+(1+2))
  refine ((hh.add (ha.ad hb).soften).add (hc.soften.real (1/2))).neg.congr fun i => ?_
  abel

namespace Frame

variable (f : Frame X)

def Valid := f.G.IsHermitian ∧ f.rowᴴ = -f.row

def target (s : ℝ) := f.G + s^2 • herm f.col
def skewPart (s : ℝ) := s • f.row + s^2 • (f.col - herm f.col)
def correction := -(1/2:ℝ) • adOp f.row (adOp f.row f.G)

theorem split (s : ℝ) : f.target s + f.skewPart s + f.tail s = f.matrix s := by
  unfold target skewPart tail
  rw [smul_sub]
  abel

theorem target_h (h : f.Valid) (s : ℝ) : (f.target s).IsHermitian := by
  simp [target,IsHermitian,conjTranspose_smul,h.1.eq,(herm_h _).eq]

theorem skew_adjoint (h : f.Valid) (s : ℝ) : (f.skewPart s)ᴴ = -f.skewPart s := by
  have hu : f.colᴴ - herm f.col = -(f.col - herm f.col) := by
    unfold herm
    module
  simp only [skewPart,conjTranspose_add,conjTranspose_smul,star_trivial,h.2,
    conjTranspose_sub,(herm_h _).eq,hu,smul_neg,neg_add]

theorem herm_sum (h : f.Valid) (s : ℝ) : herm (f.target s + f.skewPart s) = f.target s := by
  rw [herm_add,herm_self (f.target_h h s),herm_zero (f.skew_adjoint h s),add_zero]

theorem main_part (h : f.Valid) (s : ℝ) : herm (f.matrix s) = f.target s + herm (f.tail s) := by
  rw [← f.split s,herm_add,f.herm_sum h]

def rest (s : ℝ) := drift (f.matrix s) -
  exp (f.skewPart s) * (f.target s + s^2 • f.correction) * exp (-f.skewPart s)

structure Slice (d : ℕ) (a : ℝ) extends Input d a where
  valid : f.Valid

set_option maxHeartbeats 1000000 in
theorem velocity (d : ℕ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) (f : Frame (Site L)),
      f.Bounded d a → f.Valid → ‖f.rest s‖ ≤ C * s^3 * volume L := by
  let v := unrestricted (fun i : Slice d a => i.L)
  have hg : Tight v 0 (fun i => i.2.f.G) := Tight.at_zero ha fun i => i.2.ok.1
  have hh : Tight v 0 (fun i => i.2.f.A) := Tight.at_zero ha fun i => i.2.ok.2.1
  have hb : Tight v 0 (fun i => i.2.f.B) := Tight.at_zero ha fun i => i.2.ok.2.2.1
  have hu : Tight v 0 (fun i => i.2.f.U) := Tight.at_zero ha fun i => i.2.ok.2.2.2.1
  have hi : Tight v 0 (fun i => i.2.f.U') := Tight.at_zero ha fun i => i.2.ok.2.2.2.2.1
  have hv : Tight v 0 (fun i => i.2.f.V) := Tight.at_zero ha fun i => i.2.ok.2.2.2.2.2.1
  have hj : Tight v 0 (fun i => i.2.f.V') := Tight.at_zero ha fun i => i.2.ok.2.2.2.2.2.2
  have hr : Tight v 0 (fun i => i.2.f.row) := hh.add (hi.add (hu.ad hg))
  have hc : Tight v 0 (fun i => i.2.f.col) :=
    (hb.add ((hj.add (hv.ad hg)).add (hu.ad hh))).add
      ((hu.ad (hi.add (hu.ad hg))).real _)
  have hh' : Tight v 0 (fun i => herm i.2.f.col) := (hc.add hc.adj).real _
  have he : Soft v 3 (fun i => i.2.f.tail i.1) := (expansion hg hh.inc (hb.up 2)
    hu.inc hi.inc (hv.up 2) (hj.up 2)).congr fun i => (scaled i.2.f i.1).symm
  have hk : Tight v 0 (fun i => i.2.f.correction) := (hr.ad (hr.ad hg)).real _
  have hshift := (hr.inc.add (((hc.sub hh').up 2).relax (by decide))).shifted (hk.up 2)
  have h : Sized v 3 (fun i => i.2.f.rest i.1) := by
    refine (drift_estimate hg (hh'.up 2) hr.inc ((hc.sub hh').up 2) he
      (fun i => i.2.f.herm_sum i.2.valid i.1)).add hshift.bound |>.congr fun i => ?_
    change (drift (i.2.f.target i.1 + i.2.f.skewPart i.1 + i.2.f.tail i.1) -
      exp (i.2.f.skewPart i.1) * i.2.f.target i.1 * exp (-(i.2.f.skewPart i.1)) +
      (1/2:ℝ) • adOp (i.1 • i.2.f.row) (adOp (i.1 • i.2.f.row) i.2.f.G)) + (i.1^2 • i.2.f.correction -
      exp (i.2.f.skewPart i.1) * (i.1^2 • i.2.f.correction) * exp (-i.2.f.skewPart i.1)) = _
    rw [split,rest,correction,mul_add,add_mul]
    simp only [adOp,Matrix.mul_smul,Matrix.smul_mul,smul_sub,sub_mul,mul_sub]
    module
  obtain ⟨C,hc₀,h⟩ := h
  refine ⟨C,hc₀,?_⟩
  filter_upwards [unrestricted_all h] with s hs L f hf hv
  exact hs ⟨⟨L,f,hf⟩,hv⟩

end Frame

end XY.Square.Pulse
