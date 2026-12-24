module

public import J1J2.MosaicTree

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}


variable {w : ℕ}

namespace Tree

/-- Each heavily used column has an optional packed Walsh table.
Zero is the instruction to use the sign characters directly. -/
def valid (n w : ℕ) (f : ℕ → ℕ) : Tree → Bool
  | .leaf x _ b => (f x == 0) || (f x == (Bucket.word b n w).toNat)
  | .fork _ l r => valid n w f l && valid n w f r

def quick (n w a j : ℕ) (f : ℕ → ℕ) : Tree → ℤ
  | .leaf x mask b =>
    bif a == x then
      bif f x == 0 then Bucket.value b n (mask &&& j)
      else
        let h := lane (w*64) (f x) (j/64)
        (lane w h (j%64):ℤ) - Bucket.bias w
    else 0
  | .fork k l r =>
    bif Nat.blt a k then quick n w a j f l else quick n w a j f r

theorem valid_spec {t : Tree} {lo hi : ℕ} {f : ℕ → ℕ}
    (hw : 0 < w) (h : t.ready n w lo hi) (hv : t.valid n w f)
    (a j : ℕ) (hj : j < 2^n) :
    t.quick n w a j f = t.look n w a j := by
  induction t generalizing lo hi with
  | leaf x mask b =>
    rw [ready,decide_eq_true_eq] at h
    obtain ⟨_,_,hb,hm,_⟩ := h
    simp only [quick,look,Bool.cond_eq_ite,beq_iff_eq]
    rw [Bucket.extract b hw hb ((Nat.and_le_right ..).trans_lt hj)]
    split
    · split
      · rfl
      next hn =>
        simp only [valid,Bool.or_eq_true,beq_iff_eq,hn,false_or] at hv
        rw [hv,Bucket.masked b hm]
        exact Bucket.extract b hw hb hj
    · rfl
  | fork k l r il ir =>
    simp only [ready,valid,Bool.and_eq_true] at h hv
    rw [quick,look,il h.1.2 hv.1,ir h.2 hv.2]

def cached (t : Tree) (n w err : ℕ) (f : ℕ → ℕ) : Form n :=
  ⟨cell t.list,fun i j =>
    bif count i n == count j n then quick n w (i ^^^ j) j f t else 0,err⟩

theorem sound_cached {t : Tree} {f : ℕ → ℕ}
    (hw : 0 < w) (h : t.ready n w 0 (2^n)) (hv : t.valid n w f) (err : ℕ) :
    Sound (t.cached n w err f) := by
  have hm := sound hw h err
  refine ⟨?_,hm.sectors,hm.inverse⟩
  intro σ τ
  have ha := hm.atCode σ τ
  simp only [cached,form,valid_spec hw h hv _ _ (code_lt τ)] at ha ⊢
  exact ha

end Tree

end Mosaic
end FrustratedXXZ
