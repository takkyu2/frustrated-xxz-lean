module

public import XXZ.Many
public import XXZ.SourceGap

/-!
# Stability for a polynomial path of invertible transfer matrices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper

open Disk

variable {X : Type} [Fintype X] {m n : ℕ} {P Q : ℂ → Op X} {A B : Op X}

def Entries (m : ℕ) (P : ℂ → Op X) : Prop :=
  ∀ i j, Deg m (fun z => P z i j)

omit [Fintype X] in
theorem Entries.const (m : ℕ) (A : Op X) : Entries m (fun _ => A) :=
  fun _ _ => Deg.const _ _

omit [Fintype X] in
theorem Entries.mono (h : Entries m P) (hm : m ≤ n) : Entries n P :=
  fun i j => (h i j).mono hm

theorem Entries.mul (h : Entries m P) (k : Entries n Q) :
    Entries (m+n) (fun z => P z * Q z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Deg.sum _ _ fun a _ => (h i a).mul (k a j)

theorem Entries.left (h : Entries n P) (A : Op X) : Entries n (fun z => A * P z) := by
  simpa only [zero_add] using (Entries.const 0 A).mul h

theorem Entries.right (h : Entries n P) (A : Op X) : Entries n (fun z => P z * A) :=
  h.mul (Entries.const 0 A)

theorem Entries.basis (h : Entries n P) : Entries n (fun z => changeBasis (P z)) :=
  (h.left _).right _

theorem Entries.fused (h : Entries n P) (v : X → ℂ) :
    Deg n (fun z => fuse (P z) v) :=
  Deg.sum _ _ fun i _ => (h i i).mul_const _

theorem Entries.ev (h : Entries n P) (ψ : Wave X) : Deg n (fun z => XY.ev ψ (P z)) := by
  simp only [XY.ev,Matrix.mulVec,dotProduct]
  exact Deg.sum _ _ fun i _ => (Deg.sum _ _ fun j _ => (h i j).mul_const _).const_mul _

structure Good (A : Op X) : Prop where
  stable : Stable (changeBasis A)
  unit : IsUnit A

theorem good_one : Good (1 : Op X) :=
  ⟨by rw [basis_one]; exact stable_one,isUnit_one⟩

theorem Good.nz (h : Good A) : NZ (changeBasis A) :=
  h.stable.nz (show IsUnit (conjugate A) from h.unit.map conjugate).ne_zero

theorem Good.mul (h : Good A) (k : Good B) : Good (A*B) :=
  ⟨by rw [basis_mul]; exact h.stable.mul k.stable,h.unit.mul k.unit⟩

structure Line (n : ℕ) (P : ℂ → Op X) : Prop where
  entries : Entries n P
  good : ∀ z : ℂ, 0 ≤ z.im → Good (P z)

theorem Line.const (h : Good A) : Line 0 (fun _ => A) := ⟨Entries.const 0 _,fun _ _ => h⟩

theorem Line.mul (h : Line m P) (k : Line n Q) : Line (m+n) (fun z => P z * Q z) :=
  ⟨h.entries.mul k.entries,fun z hz => (h.good z hz).mul (k.good z hz)⟩

theorem Line.mono (h : Line m P) (hm : m ≤ n) : Line n P := ⟨h.entries.mono hm,h.good⟩

theorem Line.left (h : Line m P) (ha : Good A) : Line m (fun z => A * P z) :=
  ⟨h.entries.left _,fun z hz => ha.mul (h.good z hz)⟩

theorem Line.right (h : Line m P) (ha : Good A) : Line m (fun z => P z * A) :=
  ⟨h.entries.right _,fun z hz => (h.good z hz).mul ha⟩

theorem close_trace (A : Op X) :
    Tendsto (fun r : ℝ => fuse (changeBasis A) (fun _ => (r:ℂ)))
      (𝓝[<] 1) (𝓝 A.trace) := by
  have hc : Continuous (fun r : ℝ => fuse (changeBasis A) (fun _ => (r:ℂ))) := by
    unfold fuse
    simp only [Disk.mono_const]
    fun_prop
  have he := (hc.continuousAt (x := 1)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hu : fuse (changeBasis A) (fun _ => ((1:ℝ):ℂ)) = A.trace := by
    conv => rhs; rw [← basis_trace A]
    simp [fuse,Disk.mono,leg,Matrix.trace]
  rwa [hu] at he

theorem Line.bound (h : Line n P) (y : ℂ) {z : ℂ} (hz : 0 < z.im) :
    ‖(P y).trace‖ ≤ spread n z y * ‖(P z).trace‖ := by
  refine le_of_tendsto_of_tendsto (close_trace (P y)).norm
    ((close_trace (P z)).norm.const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with r hr hr'
  have hv : Inside (fun _ : X => (r:ℂ)) :=
    fun _ => by simpa only [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ r from le_of_lt hr')]
      using (show r < 1 from hr)
  obtain ⟨p,hp,he⟩ := h.entries.basis.fused (fun _ => (r:ℂ))
  have hf : Free p := fun w hw => (he w).trans_ne ((h.good w hw.le).nz.fuse_ne hv)
  simpa only [he] using hf.bound hp hz y

end XY.Square.Upper
