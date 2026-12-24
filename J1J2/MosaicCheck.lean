module

public import J1J2.MosaicForm

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}

variable (p : Form n) (a : Index n)

def Form.compressed (q : ℕ) (s : Bits) (i j : ℕ) : ℤ :=
  let t := fun k => p.table (a.orbit q i 0) (a.orbit q j k)
  Prices.sum4 s 0 t + sign s.z*Prices.sum4 s 4 t

theorem Form.compressed_eq {q d : ℕ} (hl : Sound p) (ha : a.actions q d)
    (hu : a.size q ≤ 2^d) (s : Bits) (i j : ℕ) (hi : i < a.size q) (hj : j < a.size q) :
    p.compressed a q s i j = small a.catalogue p.cell q s i j := by
  have h0 : a.orbit q i 0 = Sector.code (a.catalogue.point q i) :=
    (a.act ha hu hi (show 0 < 8 by decide)).symm
  have h (k) (hk : k < 8) :
      p.table (a.orbit q i 0) (a.orbit q j k) =
      p.cell (a.catalogue.point q i)
        (frameAct (a.frame q) (Index.flags k) (a.catalogue.point q j)) := by
    rw [h0,← a.act ha hu hj hk,hl.atCode]
  unfold Form.compressed Prices.sum4
  simp only [Nat.reduceAdd,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]
  rfl

open SquareBand

namespace Block

variable {p : Form n} {a : Index n} {q d : ℕ} {s : Bits} (g : Factor)

def line (p : Form n) (a : Index n) (q d : ℕ) (s : Bits) (i : ℕ) :=
  bif Nat.ble (i+1) (a.size q) then
    scan (fun j => bif Nat.ble j i then
      test (p.compressed a q s) g.fmt g.d g.row p.err i j else true) d 0
  else true

theorem check (hf : g.fmt.ready g.d) (ht : scan (line g p a q d s) d 0)
    (hl : Sound p) (ha : a.actions q d)
    (hu : a.size q ≤ 2^d) (hv : Respects (a.frame q) p.cell) :
    Close (· < a.size q) (small a.catalogue p.cell q s) p.err := by
  apply Close.gram hf g.row
  · intro i j _ _
    exact hv.sym_project s _ _
  intro i j hi hj
  have h0 := scan_at ht (j:=i) (Nat.zero_le _) (by rw [zero_add]; exact hi.trans_le hu)
  have hb : Nat.ble (i+1) (a.size q) := Nat.ble_eq.mpr hi
  simp only [line,hb,Bool.cond_true] at h0
  have h1 := scan_at h0 (j:=j) (Nat.zero_le _)
    (by rw [zero_add]; exact hj.trans_lt (hi.trans_le hu))
  have hc : Nat.ble j i := Nat.ble_eq.mpr hj
  simp only [hc,Bool.cond_true] at h1
  unfold Fold.test at h1 ⊢
  rwa [p.compressed_eq a hl ha hu s i j hi (hj.trans_lt hi)] at h1


end Block

theorem triad {a : Index n} {p : Form n} {q : ℕ}
    (h : (a.catalogue.frame q).z = id)
    (hc : ∀ x y, Close (· < a.size q)
      (small a.catalogue p.cell q ⟨x,y,false⟩) p.err)
    (s : Bits) :
    Close (· < a.size q) (small a.catalogue p.cell q s) p.err := by
  rcases s with ⟨x,y,_|_⟩
  · exact hc x y
  have hh := zero_odd (A:=p.cell) (b:=⟨x,y,true⟩) (P:=fun _ => True)
    h rfl (Nat.cast_nonneg p.err)
  exact hh.pull (Nat.cast_nonneg p.err) (fun _ => 1) (a.catalogue.point q)
    (fun _ _ _ => trivial) (by simp) (by intros; simp [Fold.small])


end Mosaic
end FrustratedXXZ
