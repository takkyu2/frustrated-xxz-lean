module

public import XXZ.Sheet.Gram.FastProof
public import XY.LocalAlgebra

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

namespace Lane

open SquareBand.Gram


structure Layout where
  width : ℕ
  stride : ℕ
  depth : ℕ

variable (g : Layout) {n : ℕ}

def fits (n : ℕ) := (Format.mk g.width g.stride n []).ready g.depth

def field (a i : ℕ) := (a >>> (g.stride * i)) % 2^g.width

def get (a i : ℕ) : ℤ := (field g a i : ℤ) - ↑(2^(g.width-1) : ℕ)

def inner (k a b : ℕ) := dot g.width g.stride k
  (packedLanes g.width g.stride k g.depth a) (packedLanes g.width g.stride k g.depth b)

variable {g}

theorem low_field (h : fits g n) (a : ℕ) {i : ℕ} (hi : i < n) :
    digit g.stride (packedLanes g.width g.stride n g.depth a).forward i =
      field g a i := by
  simp only [fits,Format.ready,Bool.and_eq_true,decide_eq_true_eq] at h
  have hw := h.1.1.1.2
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit,field,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,mul_comm g.stride i]
  by_cases hj : j < g.stride
  · have he : i*g.stride+j < g.stride*n := by
      have he := Nat.mul_le_mul_right g.stride hi
      rw [Nat.succ_mul, mul_comm n g.stride] at he
      omega
    simp only [packedLanes,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,
      Nat.testBit_and,mask_test hw hi hj,decide_eq_true hj,decide_eq_true he,Bool.true_and,
      Bool.and_comm]
  have hj' : ¬ j < g.width := by omega
  simp [hj,hj']

theorem pack_eq (h : fits g n) (a : ℕ) :
    ∃ u, unpack g.width g.stride u n = packedLanes g.width g.stride n g.depth a ∧
      ∀ i < n, Gram.entry g.width u i = get g a i := by
  have hf := h
  simp only [fits,Format.ready,Bool.and_eq_true,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨_, hw⟩,hd⟩,_⟩,hs⟩ := hf
  let p := packedLanes g.width g.stride n g.depth a
  let u := project g.width g.stride n p.forward
  have ha : p.forward < 2^(g.stride*n) := by
    simp only [p,packedLanes,Nat.shiftLeft_eq,one_mul]
    exact Nat.mod_lt _ (by positivity)
  have hb : p.backward < 2^(g.stride*n) := by
    simp only [p,packedLanes,Nat.shiftLeft_eq,one_mul]
    exact Nat.mod_lt _ (by positivity)
  have hx (i : ℕ) (hi : i < n) : digit g.width u i = digit g.stride p.forward i :=
    project_digit (fun _ hj => fwd_bound hw hj _ _) hi
  refine ⟨u,?_,fun i hi => ?_⟩
  · have he := ordinary_fwd hw ha hx
    have hr := ordinary_bwd (x:=u) hw hb (by
      intro i hi
      rw [hx _ (by omega)]
      exact (bwd_digit hd hi _).symm)
    have ht : (unpack g.width g.stride u n).total = p.total := by
      rw [← ordinary_total hs, he]
      simp only [p,packedLanes,Nat.shiftLeft_eq,one_mul]
    let q := unpack g.width g.stride u n
    change Packed.mk q.forward q.backward q.total = Packed.mk p.forward p.backward p.total
    rw [show q.forward = _ from he,show q.backward = _ from hr,show q.total = _ from ht]
  · rw [Gram.entry,get,hx i hi,low_field h a hi]

theorem inner_eq (h : fits g n) (a b : ℕ) :
    inner g n a b = ∑ i ∈ range n, get g a i * get g b i := by
  obtain ⟨u,hu,ha⟩ := pack_eq h a
  obtain ⟨v,hv,hb⟩ := pack_eq h b
  simp only [fits,Format.ready,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [inner,←hu,←hv,Gram.dot_eq h.1.2]
  exact sum_congr rfl fun i hi => by rw [ha i (mem_range.mp hi),hb i (mem_range.mp hi)]

end Lane

end Seam

end FrustratedXXZ
