module

public import J1J2.MosaicTape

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


namespace Tape

variable {u : Idx → ℝ} {b : Book} {f : Idx → View}

def useTag (b : Book) (a : Mask) (v : ℤ) :=
  bif v == 0 then zero
  else
    let x := b.find a
    bif (x.tag.x == a.x) && (x.tag.z == a.z) then
      single x.index (v * Fold.sign x.negative)
    else error

def values (ω : State) (f : Idx → View) : Idx → ℝ := fun i => (f i).read ω

theorem tag_model (h : b.audit f) (hw : TI ω) (hb : Balanced ω) (a : Mask) (v : ℤ) :
    Models (values ω f) (useTag b a v) ((v:ℝ)*signal ω a) := by
  simp only [useTag,Bool.cond_eq_ite,beq_iff_eq,Bool.and_eq_true]
  split
  next ht =>
    rw [ht,Int.cast_zero,zero_mul]
    exact exact_zero
  split
  next ht =>
    have hx : (b.find a).tag = a := by
      generalize (b.find a) = x at ht ⊢
      cases x with
      | mk t i n o =>
        cases t
        cases a
        exact Mask.mk.injEq .. |>.mpr ht
    have hv := Origin.spec (o:=(b.find a).witness)
      (a:=(b.find a).tag) (b:=f (b.find a).index) (negative:=(b.find a).negative)
      (b.checked h _) hw hb
    refine (exact_single _ _).congr ?_
    rw [hx] at hv
    rw [hv,Int.cast_mul,mul_assoc]
    rfl
  exact exact_error

def many (F : ℕ → Tape) : ℕ → Tape
  | 0 => zero
  | n+1 => (many F n).add (F n)

theorem many_model {F : ℕ → Tape} {g : ℕ → ℝ}
    (h : ∀ i < n, Models u (F i) (g i)) :
    Models u (many F n) (∑ i : Fin n, g i.val) := by
  induction n with
  | zero => simpa [many] using (exact_zero (u:=u))
  | succ n ih =>
    rw [many,Fin.sum_univ_castSucc]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

def spool (b : Book) (x : ℕ) : Bucket → Tape
  | [] => zero
  | v::t => (useTag b ⟨x,v.bits⟩ v.weight).add (spool b x t)

theorem spool_model (h : b.audit f) (hw : TI ω) (hb : Balanced ω) (x : ℕ) (l : Bucket) :
    Models (values ω f) (spool b x l) (credit ω (Bucket.series x l)) := by
  induction l with
  | nil => exact exact_zero
  | cons v t ih =>
    rw [spool]
    simp only [Bucket.series,credit,List.map_cons,List.sum_cons] at ih ⊢
    exact (tag_model h hw hb _ _).add ih

def sheet (b : Book) : Tree → Tape
  | .leaf x _ l => spool b x l
  | .fork _ l r => (sheet b l).add (sheet b r)

theorem sheet_model (h : b.audit f) (hw : TI ω) (hb : Balanced ω) (t : Tree) :
    Models (values ω f) (sheet b t) (credit ω t.list) := by
  induction t with
  | leaf x m l => exact spool_model h hw hb x l
  | fork k l r il ir =>
    rw [sheet]
    refine (il.add ir).congr ?_
    simp [Tree.list,credit]

end Tape

end Mosaic
end FrustratedXXZ
