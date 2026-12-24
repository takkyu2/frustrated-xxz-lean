module

public import J1J2.FoldPrices

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Fold

open Sector Diag

variable {α β : Type} {P : α → Prop} {Q : β → Prop} {ε : ℝ}

variable {n : ℕ} {l : List (Link n)} {σ τ : Spin n} {u : ℤ}

open SquareBand

/-- Compressed lower-triangular Gram factor whose rank may be smaller than the number of orbit representatives. -/
structure Factor where
  fmt : Gram.Format
  d : ℕ
  row : ℕ → ℕ

namespace Factor

variable {p : Prices} {a : Index n} {q d : ℕ} {s : Bits} (g : Factor)

def line (p : Prices) (a : Index n) (q d : ℕ) (s : Bits) (i : ℕ) :=
  bif Nat.ble (i+1) (a.size q) then
    scan (fun j => bif Nat.ble j i then
      test (p.compressed a q s) g.fmt g.d g.row p.err i j else true) d 0
  else true

theorem check (hf : g.fmt.ready g.d) (ht : scan (g.line p a q d s) d 0)
    (hl : scan (p.label l) n 0) (ha : a.actions q d)
    (hu : a.size q ≤ 2^d) (hv : Respects (a.frame q) (kernel l p.cap)) :
    Close (· < a.size q) (small a.catalogue (kernel l p.cap) q s) p.err := by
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
  unfold test at h1 ⊢
  rwa [p.compressed_eq a hl ha hu s i j hi (hj.trans_lt hi)] at h1

end Factor

theorem zero_odd {F : Frame α} {A : α → α → ℤ} {b : Bits}
    (h : F.z = id) (hb : b.z = true) (he : 0 ≤ ε) :
    Close P (Fold.project F A b) ε := by
  refine ⟨fun i j => (fun _ : α => (0:ℝ)) i * (fun _ => (0:ℝ)) j,
    Positive.outer (fun _ => (0:ℝ)),?_⟩
  intro i j _ _
  simpa [Fold.project,part,h,hb,sign] using he

theorem triad {a : Index n} {p : Prices} {q : ℕ}
    (h : (a.catalogue.frame q).z = id)
    (hc : ∀ x y, Close (· < a.size q)
      (small a.catalogue (kernel l p.cap) q ⟨x,y,false⟩) p.err)
    (s : Bits) :
    Close (· < a.size q) (small a.catalogue (kernel l p.cap) q s) p.err := by
  rcases s with ⟨x,y,_|_⟩
  · exact hc x y
  have hh := zero_odd (A:=kernel l p.cap) (b:=⟨x,y,true⟩) (P:=fun _ => True)
    h rfl (Nat.cast_nonneg p.err)
  exact hh.pull (Nat.cast_nonneg p.err) (fun _ => 1) (a.catalogue.point q)
    (fun _ _ _ => trivial) (by simp) (by intros; simp [small])

end Fold
end FrustratedXXZ
