module

public import J1J2.SeamDensity

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

variable {r d k : Type} {n L : ℕ}

abbrev Slice (r : Type) (n : ℕ) := Fin n × r
abbrev Labels (r : Type) (n : ℕ) := Fin n → Config r

def coords : Labels r n ≃ Config (Slice r n) where
  toFun x a := x a.1 a.2
  invFun x l y := x (l,y)
  left_inv _ := rfl
  right_inv _ := rfl

def sectionAt (i : Bath.Starts L n) : Slice r n ↪ Slice r L :=
  Function.Embedding.prodMap ⟨Bath.index i,Bath.index_injective i⟩ (Function.Embedding.refl r)

theorem outside (i : Bath.Starts L n) (x y : Labels r L) :
    (splitConfig (sectionAt (r := r) i) (coords x)).1 =
      (splitConfig (sectionAt i) (coords y)).1 ↔
        (Bath.segment (Config r) i x).2 = (Bath.segment (Config r) i y).2 := by
  have hi := Bath.fits (L := L) (k := n) i
  constructor
  · intro h
    apply Prod.ext
    · funext j a
      rw [Bath.segment_left, Bath.segment_left]
      apply congrFun h (⟨(⟨j.val,by omega⟩,a),?_⟩ : Exterior (sectionAt (L:=L) (n:=n) i))
      rintro ⟨⟨l,b⟩,he⟩
      have he' : i.val+l.val = j.val := congrArg (fun t => t.1.val) he
      omega
    · funext j a
      rw [Bath.segment_right, Bath.segment_right]
      apply congrFun h (⟨(⟨i.val+n+j.val,by omega⟩,a),?_⟩ : Exterior (sectionAt (L:=L) (n:=n) i))
      rintro ⟨⟨l,b⟩,he⟩
      have he' : i.val+l.val = i.val+n+j.val := congrArg (fun t => t.1.val) he
      omega
  · intro h
    funext p
    obtain ⟨⟨j,a⟩,hj⟩ := p
    change x j a = y j a
    by_cases hleft : j.val < i.val
    · exact congrFun (congrFun (congrArg Prod.fst h) ⟨j.val,hleft⟩) a
    have hright : i.val+n ≤ j.val := by
      by_contra! hz
      apply hj
      refine ⟨(⟨j.val-i.val,by omega⟩,a),Prod.ext (Fin.ext ?_) rfl⟩
      change i.val+(j.val-i.val) = j.val
      omega
    let t : Fin (L-(i.val+n)) := ⟨j.val-(i.val+n),by omega⟩
    have e := congrFun (congrArg Prod.snd h) t
    change (Bath.segment (Config r) i x).2.2 t = (Bath.segment (Config r) i y).2.2 t at e
    rw [Bath.segment_right, Bath.segment_right] at e
    rw [show (⟨i.val+n+t.val,by unfold t; omega⟩ : Fin L) = j by ext; unfold t; simp; omega] at e
    exact congrFun e a

variable [Fintype r] [Fintype k] [Fintype d] [DecidableEq d]
variable {K : k → Config r → Strip.Mat d} {ρ : Strip.Mat d}

def finite (K : k → Config r → Strip.Mat d) (ρ : Strip.Mat d) (n : ℕ) :
    Table (Slice r n) := table coords (Strip.state (Strip.chain K n) ρ)

theorem finite_state (h : Strip.Flow K ρ ρ) (hd : ρ.PosSemidef) (ht : ρ.trace = 1) (n : ℕ) :
    finite K ρ n ∈ ensembles _ := by
  apply normal _ (Strip.state_positive _ hd)
  rw [(h.chain n).state_trace,ht]

theorem translate (i : Bath.Starts L n) (A : Op (Slice r n))
    (x y : Labels r L) :
    extendOp (sectionAt i) A (coords x) (coords y) =
      if (Bath.segment (Config r) i x).2 = (Bath.segment (Config r) i y).2
      then A (coords (Bath.segment (Config r) i x).1) (coords (Bath.segment (Config r) i y).1)
      else 0 := by
  have h (z : Labels r L) : coords z ∘ sectionAt (n := n) i =
      coords (Bath.segment (Config r) (k := n) i z).1 := by
    funext t
    change z (Bath.index i t.1) t.2 = (Bath.segment (Config r) i z).1 t.1 t.2
    rw [Bath.segment_center]
  simp only [extendOp, Matrix.of_apply, outside, h]

set_option maxHeartbeats 600000 in
theorem finite_pull (h : Strip.Flow K ρ ρ) (i : Bath.Starts L n) :
    pull (sectionAt i) (finite K ρ L) = finite K ρ n := by
  funext w
  simp only [pull_apply,finite,table,← extend_word,value]
  let e := Bath.segment (Config r) (L:=L) (k:=n) i
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs =>
    enter [2,a]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← h.segment i x y,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [translate, show Bath.segment (Config r) (L:=L) (k:=n) i = e from rfl,
    Equiv.apply_symm_apply, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rfl

end Seam

end FrustratedXXZ
