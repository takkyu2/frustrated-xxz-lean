module

public import J1J2.MosaicLane
public import J1J2.MosaicSeries

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}

open Stencil

variable {w z : ℕ}


structure Coeff where
  bits : ℕ
  weight : ℤ
deriving DecidableEq

abbrev Bucket := List Coeff

namespace Bucket

def series (x : ℕ) (b : Bucket) : Series :=
  b.map fun a => ⟨⟨x,a.bits⟩,a.weight⟩

def norm (b : Bucket) := (b.map (fun a => |a.weight|)).sum

def value (b : Bucket) (n i : ℕ) :=
  (b.map fun a => a.weight * parity (a.bits &&& i) n).sum

def bias (w : ℕ) : ℤ := 2^(w-1)

def word (b : Bucket) (n w : ℕ) : ℤ :=
  bias w * walsh w 0 n + (b.map fun a => a.weight * walsh w a.bits n).sum

def read (b : Bucket) (n w i : ℕ) : ℤ :=
  let h := lane (w*64) (word b n w).toNat (i/64)
  (lane w h (i%64):ℤ) - bias w

theorem bound (b : Bucket) (n i : ℕ) : |value b n i| ≤ norm b := by
  induction b with
  | nil => simp [norm,value]
  | cons a b ih =>
    simp only [value,norm,List.map_cons,List.sum_cons]
    refine (abs_add_le ..).trans (add_le_add ?_ ih)
    rw [abs_mul,parity_abs,mul_one]

theorem word_eq (b : Bucket) (n w : ℕ) :
    word b n w = ∑ i ∈ range (2^n), (bias w + value b n i) * ((2:ℤ)^w)^i := by
  induction b with
  | nil =>
    simp only [word,value,List.map_nil,List.sum_nil,add_zero,walsh_eq,Finset.mul_sum]
    simp [parity_zero]
  | cons a b ih =>
    have he : word (a::b) n w = word b n w + a.weight * walsh w a.bits n := by
      simp only [word,List.map_cons,List.sum_cons]
      ring
    rw [he,ih,walsh_eq,Finset.mul_sum,← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [value,List.map_cons,List.sum_cons]
    ring

theorem extract (b : Bucket) (hw : 0 < w) (hb : norm b < bias w)
    (hi : i < 2^n) : read b n w i = value b n i := by
  have hh : ∀ j < 2^n, 0 ≤ bias w + value b n j ∧ bias w + value b n j < (2:ℤ)^w := by
    intro j _
    have hl := abs_lt.mp ((bound b n j).trans_lt hb)
    have hu : (2:ℤ)^w = bias w * 2 := by
      unfold bias
      rw [← pow_succ, Nat.sub_add_cancel hw]
    omega
  dsimp only [read]
  rw [lane_lane w 64 (Nat.mod_lt _ (by decide)),Nat.div_add_mod,
    lane_eq _ hh (word_eq b n w) hi]
  ring

theorem raw_eq (b : Bucket) (x : ℕ) (σ τ : Spin n) :
    raw (series x b) σ τ =
      if code σ ^^^ code τ = x then value b n (code τ) else 0 := by
  by_cases h : code σ ^^^ code τ = x <;>
    simp [h,raw,series,Term.price,Mask.entry,phaseAt,value,Function.comp_def]

theorem masked (b : Bucket) {mask : ℕ} (h : ∀ a ∈ b, a.bits &&& mask = a.bits) (n i : ℕ) :
    value b n (mask &&& i) = value b n i := by
  unfold value
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [← Nat.and_assoc, h a ha]

end Bucket

end Mosaic
end FrustratedXXZ
