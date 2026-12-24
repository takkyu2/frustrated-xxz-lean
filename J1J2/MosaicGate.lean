module

public import J1J2.MosaicCache

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}


namespace Tree

variable {w : ℕ}

def marked (bits : ℕ) : Tree → Bool
  | .leaf x _ _ => bits.testBit x
  | .fork _ l r => l.marked bits && r.marked bits

theorem miss {t : Tree} {bits a : ℕ} (hm : t.marked bits)
    (h : bits.testBit a = false) (n w j : ℕ) (f : ℕ → ℕ) :
    t.quick n w a j f = 0 := by
  induction t with
  | leaf x u b =>
    have he : a ≠ x := by
      intro he
      subst a
      change bits.testBit x = true at hm
      simp [h] at hm
    simp [quick,he]
  | fork k l r il ir =>
    simp only [marked,Bool.and_eq_true] at hm
    rw [quick,il hm.1,ir hm.2]
    simp

def sparse (t : Tree) (n w err bits : ℕ) (f : ℕ → ℕ) : Form n :=
  ⟨cell t.list,fun i j =>
    let a := i ^^^ j
    bif bits.testBit a then
      bif count i n == count j n then t.quick n w a j f else 0
    else 0,err⟩

theorem sound_sparse {t : Tree} {f : ℕ → ℕ} {bits : ℕ}
    (hw : 0 < w) (h : t.ready n w 0 (2^n))
    (hv : t.valid n w f) (hm : t.marked bits) (err : ℕ) :
    Sound (t.sparse n w err bits f) := by
  have hc := sound_cached hw h hv err
  refine ⟨?_,hc.sectors,hc.inverse⟩
  intro σ τ
  have ha := hc.atCode σ τ
  change _ = cell t.list σ τ
  dsimp only [sparse,cached] at ha ⊢
  cases hz : bits.testBit (code σ ^^^ code τ)
  · rw [miss hm hz] at ha
    simpa using ha
  · exact ha

end Tree

end Mosaic
end FrustratedXXZ
