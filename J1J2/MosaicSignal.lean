module

public import J1J2.MosaicSpoke
public import J1J2.MosaicLookup

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {ω : State} {K t g : ℝ}


open Diamond Stencil TorusFee TorusFee.Harmonic Auxiliary

variable {w r : ℕ}


def signal (ω : State) (a : Mask) :=
  (∑ θ, (moment (pull (place θ) ω) (a.op 13)).re) / 8

def credit (ω : State) (l : Series) :=
  (l.map fun a => (a.weight:ℝ) * signal ω a.tag).sum

theorem credit_eq (ω : State) (l : Series) :
    credit ω l = (∑ θ, total (pull (place θ) ω) l)/8 := by
  induction l with
  | nil => simp [credit,total]
  | cons a l ih =>
    rw [credit,List.map_cons,List.sum_cons]
    rw [show (l.map (fun a => (a.weight:ℝ) * signal ω a.tag)).sum = credit ω l from rfl,ih]
    simp only [total,List.map_cons,List.sum_cons,measurement,signal,sum_add_distrib,
      ← Finset.mul_sum]
    ring

def PositiveBlock (l : Series) (err : ℕ) :=
  ∀ ω, TI ω → XY.Symmetric ω → -(err:ℝ)*2^13 ≤ credit ω l

theorem positive_of_blocks {l : Series} {A : Form 13} {c : Catalogue 13}
    (ha : A.cell = cell l) (h : Sound A) (hc : Covers c)
    (hv : ∀ q ≤ 13/2, Respects (c.frame q) A.cell)
    (hp : ∀ q ≤ 13/2, ∀ s : Bits, Close (· < c.size q) (small c A.cell q s) A.err) :
    PositiveBlock l A.err := by
  intro ω hw hs
  have he := sum_le_sum (s:=(univ : Finset (Fin 8)))
    (fun θ _ => evaluate ha h hc hv hp hw hs (place θ))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [credit_eq]
  push_cast at he
  linarith only [he]

def Rod.signs (b e : Rod) := b.tag.factor e.tag 13 + e.tag.factor b.tag 13

theorem noise_single (x y : Rod) (m : Table Node) :
    noise m x y = -(x.tag.factor y.tag 13:ℝ) *
      (moment m ((x.tag.join y.tag).op 13)).re := by
  have hx : x.opᴴ = -x.op := Auxiliary.bond_star x.ne
  have hy : y.tag.x < 2^13 := single_lt y.dst
  rw [noise,hx,neg_mul,← x.tag_eq,← y.tag_eq,Mask.product _ _ hy,← neg_smul,moment_smul]
  simp [Complex.mul_re]

theorem noise_score (hw : TI ω) (x y : Rod) :
    (∑ θ, noise (pull (place θ) ω) x y)/8 =
      -(x.signs y:ℝ)/2 * signal ω (x.tag.join y.tag) := by
  have hxy (m : Table Node) (hm : Rep m) : noise m x y = noise m y x := by
    rw [noise,noise,← Complex.conj_re (moment m _),← hm.adj,conjTranspose_mul,
      conjTranspose_conjTranspose]
  have htag : y.tag.join x.tag = x.tag.join y.tag := by
    simp [Mask.join,Nat.xor_comm]
  have he : ∑ θ, noise (pull (place θ) ω) x y =
      ∑ θ, noise (pull (place θ) ω) y x := by
    exact sum_congr rfl fun θ _ => hxy _ (hw.1.valid.rep _)
  simp only [noise_single,htag,← Finset.mul_sum] at he
  simp only [noise_single,signal,← Finset.mul_sum,Rod.signs,Int.cast_add]
  linarith only [he]

theorem Grid.cross_mean {c : Grid w} (x : Rod) (u : Fin (Count w) → ℝ) (ω : State) :
    (∑ θ, c.crossAt x u ω θ)/8 =
    (-4)*u (c.addr x.src)*average (transverseKernel ω) (label x.src x.dst) +
       4*u (c.addr x.dst)*average (zPair ω) (label x.src x.dst) := by
  simp only [crossAt,sum_add_distrib,← Finset.mul_sum,Diamond.reduce x.ne]
  ring

end Mosaic
end FrustratedXXZ
