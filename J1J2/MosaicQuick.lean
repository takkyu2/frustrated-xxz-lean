module

public import J1J2.MosaicCheck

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

def Form.double4 (q : ℕ) (s : Bits) (i j : ℕ) : ℤ :=
  let t := fun k => p.table (a.orbit q i 0) (a.orbit q j k)
  let v := Prices.sum4 s 0 t
  v + sign s.z*v

theorem Form.double4_eq {q d : ℕ} (hz : (a.frame q).z = id) (hl : Sound p) (ha : a.actions q d)
    (hu : a.size q ≤ 2^d) (s : Bits) (i j : ℕ) (hi : i < a.size q) (hj : j < a.size q) :
    p.double4 a q s i j = small a.catalogue p.cell q s i j := by
  rw [← p.compressed_eq a hl ha hu s i j hi hj]
  have hz' (k : ℕ) (hk : k < 4) : a.orbit q j (k+4) = a.orbit q j k := by
    rw [← a.act ha hu hj (show k+4 < 8 by omega),← a.act ha hu hj (show k < 8 by omega)]
    interval_cases k <;> simp [frameAct,Index.flags,hz,Nat.testBit]
  unfold Form.double4 Form.compressed Prices.sum4
  have h4 := hz' 0 (by decide)
  have h5 := hz' 1 (by decide)
  have h6 := hz' 2 (by decide)
  have h7 := hz' 3 (by decide)
  norm_num only at h4 h5 h6 h7 ⊢
  rw [h4,h5,h6,h7]

open SquareBand

namespace Quick

variable {p : Form n} {a : Index n} {q d : ℕ} {s : Bits} (g : Factor)

def line (p : Form n) (a : Index n) (q d : ℕ) (s : Bits) (i : ℕ) :=
  bif Nat.ble (i+1) (a.size q) then
    scan (fun j => bif Nat.ble j i then
      test (p.double4 a q s) g.fmt g.d g.row p.err i j else true) d 0
  else true

theorem check (hz : (a.frame q).z = id) (hf : g.fmt.ready g.d) (ht : scan (line g p a q d s) d 0)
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
  rwa [p.double4_eq a hz hl ha hu s i j hi (hj.trans_lt hi)] at h1


end Quick


end Mosaic
end FrustratedXXZ
